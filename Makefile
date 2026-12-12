export PATH := $(HOME)/.elan/bin:$(PATH)

FLOW_DIR ?= ../FLOW
FLOW_LEAN_DIR := $(FLOW_DIR)/build/lean
FLOW_OLEAN := $(FLOW_LEAN_DIR)/Flow.olean
BUILD := build
LEAN_BUILD := $(BUILD)/lean
LEAN_BIN ?= $(or $(shell command -v lean 2>/dev/null),$(HOME)/.elan/bin/lean)
LEANCHECKER ?= $(or $(shell command -v leanchecker 2>/dev/null),$(HOME)/.elan/bin/leanchecker)
PYTHON ?= python3
AUDITOR ?= $(or $(wildcard ../Auditor/build/auditor),$(shell command -v auditor 2>/dev/null),$(HOME)/.local/bin/auditor)

QUA_MODS := QeccCliffordT Wave3QeccCliffordTCert Wave4QuantumCert Wave7QuantumCert Wave8QuantumCert Wave11QuantumCert Wave12QuantumCert Wave13C3zHardening Wave13QeccCwsHardening WignerMagicTheory HolographicMagicTheory
QUA_OLEANS := $(patsubst %,$(LEAN_BUILD)/Qua/%.olean,$(QUA_MODS))
QUA_CHECKS := $(patsubst %,$(LEAN_BUILD)/Qua/%.checked,$(QUA_MODS))
JOBS ?= 4

.PHONY: all lean fast-lean test verify fast-verify clean

all: lean

$(FLOW_OLEAN):
	$(MAKE) -C $(FLOW_DIR) lean

$(LEAN_BUILD)/Qua/QeccCliffordT.olean: Qua/QeccCliffordT.lean
	@mkdir -p $(LEAN_BUILD)/Qua
	$(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua/Wave3QeccCliffordTCert.olean: Qua/Wave3QeccCliffordTCert.lean $(LEAN_BUILD)/Qua/QeccCliffordT.olean
	@mkdir -p $(LEAN_BUILD)/Qua
	LEAN_PATH=$(LEAN_BUILD) $(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua/Wave4QuantumCert.olean: Qua/Wave4QuantumCert.lean $(LEAN_BUILD)/Qua/Wave3QeccCliffordTCert.olean
	@mkdir -p $(LEAN_BUILD)/Qua
	LEAN_PATH=$(LEAN_BUILD) $(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua/Wave7QuantumCert.olean: Qua/Wave7QuantumCert.lean $(LEAN_BUILD)/Qua/QeccCliffordT.olean
	@mkdir -p $(LEAN_BUILD)/Qua
	LEAN_PATH=$(LEAN_BUILD) $(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua/Wave8QuantumCert.olean: Qua/Wave8QuantumCert.lean $(LEAN_BUILD)/Qua/Wave7QuantumCert.olean
	@mkdir -p $(LEAN_BUILD)/Qua
	LEAN_PATH=$(LEAN_BUILD) $(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua/Wave11QuantumCert.olean: Qua/Wave11QuantumCert.lean $(LEAN_BUILD)/Qua/Wave7QuantumCert.olean
	@mkdir -p $(LEAN_BUILD)/Qua
	LEAN_PATH=$(LEAN_BUILD) $(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua/Wave12QuantumCert.olean: Qua/Wave12QuantumCert.lean $(LEAN_BUILD)/Qua/QeccCliffordT.olean $(LEAN_BUILD)/Qua/Wave7QuantumCert.olean
	@mkdir -p $(LEAN_BUILD)/Qua
	LEAN_PATH=$(LEAN_BUILD) $(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua/Wave13C3zHardening.olean: Qua/Wave13C3zHardening.lean $(LEAN_BUILD)/Qua/QeccCliffordT.olean $(LEAN_BUILD)/Qua/Wave7QuantumCert.olean $(LEAN_BUILD)/Qua/Wave12QuantumCert.olean
	@mkdir -p $(LEAN_BUILD)/Qua
	LEAN_PATH=$(LEAN_BUILD) $(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua/Wave13QeccCwsHardening.olean: Qua/Wave13QeccCwsHardening.lean $(LEAN_BUILD)/Qua/QeccCliffordT.olean
	@mkdir -p $(LEAN_BUILD)/Qua
	LEAN_PATH=$(LEAN_BUILD) $(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua/WignerMagicTheory.olean: Qua/WignerMagicTheory.lean
	@mkdir -p $(LEAN_BUILD)/Qua
	$(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua/HolographicMagicTheory.olean: Qua/HolographicMagicTheory.lean $(LEAN_BUILD)/Qua/WignerMagicTheory.olean
	@mkdir -p $(LEAN_BUILD)/Qua
	LEAN_PATH=$(LEAN_BUILD) $(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua.olean: Qua.lean $(FLOW_OLEAN)
	@mkdir -p $(LEAN_BUILD)
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua/%.checked: $(LEAN_BUILD)/Qua/%.olean
	LEAN_PATH=$(LEAN_BUILD) $(LEANCHECKER) Qua.$* && touch $@

$(LEAN_BUILD)/Qua.checked: $(LEAN_BUILD)/Qua.olean
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEANCHECKER) Qua && touch $@

fast-lean: $(QUA_CHECKS) $(LEAN_BUILD)/Qua.checked
	@echo "[QUA] PASS (incremental): all 11 Lean 4 modules + Qua leanchecker verified"

lean: $(QUA_OLEANS) $(LEAN_BUILD)/Qua.olean
	@printf '%s\n' $(QUA_MODS) | xargs -P $(JOBS) -I {} sh -c 'LEAN_PATH="$(LEAN_BUILD)" "$(LEANCHECKER)" Qua."$$1" || exit 255' _ {}
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEANCHECKER) Qua
	@echo "[QUA] PASS: all 11 Lean 4 modules compiled & leanchecker verified"

test:
	$(PYTHON) prototypes/qua_proto.py selftest

verify: lean test
	$(AUDITOR) scan -C . --bugs --strict
	@echo "=== QUA Track B: Lean 4 + Prototype + Auditor PASS ==="

fast-verify: fast-lean test
	$(AUDITOR) scan -C . --bugs --strict
	@echo "=== QUA Track B (Incremental fast-verify): PASS ==="

clean:
	rm -rf $(BUILD)
