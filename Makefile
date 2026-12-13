export PATH := $(HOME)/.elan/bin:$(PATH)

FLOW_DIR ?= ../FLOW
FLOW_LEAN_DIR := $(FLOW_DIR)/build/lean
FLOW_OLEAN := $(FLOW_LEAN_DIR)/Flow.olean
INFO_DIR ?= ../INFO
INFO_LEAN_DIR := $(INFO_DIR)/build/lean
BUILD := build
LEAN_BUILD := $(BUILD)/lean
LEAN_BIN ?= $(or $(shell command -v lean 2>/dev/null),$(HOME)/.elan/bin/lean)
LEANCHECKER ?= $(or $(shell command -v leanchecker 2>/dev/null),$(HOME)/.elan/bin/leanchecker)
PYTHON ?= python3
AUDITOR ?= $(or $(wildcard ../Auditor/build/auditor),$(shell command -v auditor 2>/dev/null),$(HOME)/.local/bin/auditor)

QUA_MODS := QeccCliffordT Wave3QeccCliffordTCert Wave4QuantumCert Wave7QuantumCert Wave8QuantumCert Wave11QuantumCert Wave12QuantumCert Wave13C3zHardening Wave13QeccCwsHardening WignerMagicTheory HolographicMagicTheory FermionicMagicTheory
QUA_OLEANS := $(patsubst %,$(LEAN_BUILD)/Qua/%.olean,$(QUA_MODS))
QUA_CHECKS := $(patsubst %,$(LEAN_BUILD)/Qua/%.checked,$(QUA_MODS))
JOBS ?= 4

.PHONY: all lean fast-lean test verify fast-verify clean

all: lean

$(FLOW_OLEAN):
	$(MAKE) -C $(FLOW_DIR) lean

$(INFO_LEAN_DIR)/Info/SuperposOrthML.olean:
	$(MAKE) -C $(INFO_DIR) build/lean/Info/SuperposOrthML.olean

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

$(LEAN_BUILD)/Qua/FermionicMagicTheory.olean: Qua/FermionicMagicTheory.lean $(LEAN_BUILD)/Qua/WignerMagicTheory.olean $(FLOW_OLEAN) $(INFO_LEAN_DIR)/Info/SuperposOrthML.olean
	@mkdir -p $(LEAN_BUILD)/Qua
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR):$(INFO_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

$(LEAN_BUILD)/Qua.olean: Qua.lean $(FLOW_OLEAN)
	@mkdir -p $(LEAN_BUILD)
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true -R . -o $@ $<

define AUDIT_FMT_CMD
	@$(PYTHON) -c 'import re; txt=open("Qua/FermionicMagicTheory.lean").read(); code=re.sub(r"/-[\s\S]*?-/", "", txt); code=re.sub(r"--.*", "", code); bad=re.findall(r"\b(sorry|axiom|native_decide|set_option)\b", code); assert not bad, f"Forbidden tokens: {bad}"; ns=[]; thms=[]; [ns.append(m.group(1)) if (m:=re.match(r"^\s*namespace\s+(\S+)", l)) else (ns.pop() if re.match(r"^\s*end\s+\S+", l) and ns else (thms.append(".".join(ns+[mt.group(1)])) if (mt:=re.match(r"^\s*theorem\s+(\S+)", l)) else None)) for l in code.splitlines()]; assert len(thms)>=8; open("$(BUILD)/AxiomAuditFMT.lean","w").write("import Qua.FermionicMagicTheory\n" + "".join(f"#print axioms {t}\n" for t in thms)); print(f"  [QUA] Auditing {len(thms)} FermionicMagicTheory theorems...")'
	@ax_fmt="$$(LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR):$(INFO_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true $(BUILD)/AxiomAuditFMT.lean)" && \
		! printf '%s\n' "$$ax_fmt" | grep -Eq 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'
endef

$(LEAN_BUILD)/Qua/FermionicMagicTheory.checked: $(LEAN_BUILD)/Qua/FermionicMagicTheory.olean
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR):$(INFO_LEAN_DIR) $(LEANCHECKER) Qua.FermionicMagicTheory
	$(AUDIT_FMT_CMD)
	@touch $@

$(LEAN_BUILD)/Qua/%.checked: $(LEAN_BUILD)/Qua/%.olean
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR):$(INFO_LEAN_DIR) $(LEANCHECKER) Qua.$* && touch $@

$(LEAN_BUILD)/Qua.checked: $(LEAN_BUILD)/Qua.olean
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR):$(INFO_LEAN_DIR) $(LEANCHECKER) Qua && touch $@

fast-lean: $(QUA_CHECKS) $(LEAN_BUILD)/Qua.checked
	@echo "[QUA] PASS (incremental): all 12 Lean 4 modules + Qua leanchecker verified"

lean: $(QUA_OLEANS) $(LEAN_BUILD)/Qua.olean
	@printf '%s\n' $(QUA_MODS) | xargs -P $(JOBS) -I {} sh -c 'LEAN_PATH="$(LEAN_BUILD):$(FLOW_LEAN_DIR):$(INFO_LEAN_DIR)" "$(LEANCHECKER)" Qua."$$1" || exit 255' _ {}
	$(AUDIT_FMT_CMD)
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR):$(INFO_LEAN_DIR) $(LEANCHECKER) Qua
	@echo "[QUA] PASS: all 12 Lean 4 modules compiled & leanchecker verified"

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
