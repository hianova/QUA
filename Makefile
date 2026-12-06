export PATH := $(HOME)/.elan/bin:$(PATH)

FLOW_DIR    ?= ../FLOW
LEAN        ?= false
LEAN_BIN    ?= lean
LEANCHECKER ?= leanchecker

.PHONY: all qcc pqc qctrl kaggle ftqc test lean-qecc metal-qecc oracle clean

all: qcc pqc qctrl
	$(MAKE) -C kaggle FLOW_DIR=$(abspath $(FLOW_DIR)) build-synth build-bootstrap

qcc:
	$(MAKE) -C qcc FLOW_DIR=$(abspath $(FLOW_DIR)) LEAN=$(LEAN) all test examples

pqc:
	$(MAKE) -C pqc FLOW_DIR=$(abspath $(FLOW_DIR)) all test

qctrl:
	$(MAKE) -C qctrl FLOW_DIR=$(abspath $(FLOW_DIR)) test demo

kaggle:
	$(MAKE) -C kaggle FLOW_DIR=$(abspath $(FLOW_DIR)) all

ftqc: qcc pqc qctrl
	$(MAKE) -C pqc FLOW_DIR=$(abspath $(FLOW_DIR)) ftqc

test:
	$(MAKE) -C qcc FLOW_DIR=$(abspath $(FLOW_DIR)) LEAN=$(LEAN) test
	$(MAKE) -C qctrl FLOW_DIR=$(abspath $(FLOW_DIR)) test demo
	$(MAKE) -C pqc FLOW_DIR=$(abspath $(FLOW_DIR)) test ftqc
	$(MAKE) -C kaggle FLOW_DIR=$(abspath $(FLOW_DIR)) verify-qcc test

lean-qecc:
	@python3 -c 'import re,sys; [sys.exit("ERROR: forbidden token(s) in " + f + ": " + str(m)) for f in ("Qua/QeccCliffordT.lean", "Qua/Wave3QeccCliffordTCert.lean", "Qua/Wave4QuantumCert.lean", "Qua/Wave7QuantumCert.lean", "Qua/Wave8QuantumCert.lean", "Qua/Wave11QuantumCert.lean") for s in [re.sub(r"--.*", "", re.sub(r"/-.*?-/", "", open(f,encoding="utf-8").read(), flags=re.S))] for m in [re.findall(r"\b(?:sorry|axiom|native_decide|set_option)\b", s)] if m]'
	@mkdir -p build/lean/Qua
	$(LEAN_BIN) -DwarningAsError=true -R . -o build/lean/Qua/QeccCliffordT.olean Qua/QeccCliffordT.lean
	LEAN_PATH=build/lean $(LEANCHECKER) Qua.QeccCliffordT
	LEAN_PATH=build/lean $(LEAN_BIN) -DwarningAsError=true -R . -o build/lean/Qua/Wave3QeccCliffordTCert.olean Qua/Wave3QeccCliffordTCert.lean
	LEAN_PATH=build/lean $(LEANCHECKER) Qua.Wave3QeccCliffordTCert
	LEAN_PATH=build/lean $(LEAN_BIN) -DwarningAsError=true -R . -o build/lean/Qua/Wave4QuantumCert.olean Qua/Wave4QuantumCert.lean
	LEAN_PATH=build/lean $(LEANCHECKER) Qua.Wave4QuantumCert
	LEAN_PATH=build/lean $(LEAN_BIN) -DwarningAsError=true -R . -o build/lean/Qua/Wave7QuantumCert.olean Qua/Wave7QuantumCert.lean
	LEAN_PATH=build/lean $(LEANCHECKER) Qua.Wave7QuantumCert
	LEAN_PATH=build/lean $(LEAN_BIN) -DwarningAsError=true -R . -o build/lean/Qua/Wave8QuantumCert.olean Qua/Wave8QuantumCert.lean
	LEAN_PATH=build/lean $(LEANCHECKER) Qua.Wave8QuantumCert
	LEAN_PATH=build/lean $(LEAN_BIN) -DwarningAsError=true -R . -o build/lean/Qua/Wave11QuantumCert.olean Qua/Wave11QuantumCert.lean
	LEAN_PATH=build/lean $(LEANCHECKER) Qua.Wave11QuantumCert
	@python3 -c 'import re,subprocess,os; env=dict(os.environ, LEAN_PATH="build/lean"); pairs=[("Qua/QeccCliffordT.lean","Qua.QeccCliffordT"),("Qua/Wave3QeccCliffordTCert.lean","Qua.Wave3QeccCliffordTCert"),("Qua/Wave4QuantumCert.lean","Qua.Wave4QuantumCert"),("Qua/Wave7QuantumCert.lean","Qua.Wave7QuantumCert"),("Qua/Wave8QuantumCert.lean","Qua.Wave8QuantumCert"),("Qua/Wave11QuantumCert.lean","Qua.Wave11QuantumCert")]; [ (src:=open(f,encoding="utf-8").read(), thms:=re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_]+)", src, re.M), assert_ok:=(thms or (_ for _ in ()).throw(AssertionError(f"no thms in {f}"))), chk:=f"build/lean/_check_{mod}.lean", open(chk,"w").write(f"import {mod}\n" + "\n".join(f"#print axioms {mod}.{t}" for t in thms) + "\n"), r:=subprocess.run(["$(LEAN_BIN)", "-DwarningAsError=true", chk], env=env, capture_output=True, text=True), os.remove(chk), print(r.stdout.strip()), (None if r.returncode==0 else (_ for _ in ()).throw(AssertionError(r.stderr))), (None if ("sorryAx" not in r.stdout and "sorryAx" not in r.stderr) else (_ for _ in ()).throw(AssertionError("sorryAx detected"))), print(f"  [PASS] {mod}: {len(thms)} public theorems verified (leanchecker + #print axioms 0 sorryAx)")) for f, mod in pairs ]'

oracle:
	FLOW_DIR=$(abspath $(FLOW_DIR)) python3 oracles/verify_qua_oracle.py

metal-qecc: build/qua_metal_qecc
	./build/qua_metal_qecc --selftest

build/qua_metal_qecc: experiments/qua_metal_qecc.mm shaders/qecc_stdform_search.metal
	@mkdir -p build
	clang++ -std=c++17 -ObjC++ -O3 -Wall -Wextra -Werror -fobjc-arc -framework Metal -framework Foundation $< -o $@

clean:
	$(MAKE) -C qcc clean
	$(MAKE) -C pqc clean
	$(MAKE) -C qctrl clean
	$(MAKE) -C kaggle clean
	rm -rf build

.PHONY: discover
discover:
	python3 ../Discover/tools/fleet_discover_pipeline.py --repo QUA
