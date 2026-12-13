# `QUA` — 全端容錯量子架構（QCC v3 × Ring-0 QEC 控制 × PQC × Magic State Cultivation）

本儲存庫整合四個互鎖的純 C17 / C++20 容錯量子子系統，並支援 **`FLOW v10.0.0` Zero-Lean 雙軌介面**（`../FLOW` via `FLOW_DIR`）：預設透過原生 `ir/*.fasm` + Z3 `QF_BV` miter 完成無 Lean 依賴建置與驗證（`LEAN=false`），同時保留 [`Qua.lean`](Qua.lean) 之位元組完全一致檢查。

---

## 目錄結構

- `qctrl/`：**Ring-0 40 位元超導晶片自主校準、Break-Even 與實時 2D / 3D 表面碼解碼引擎**
  - `qctrl_ring0.h` / `qctrl_decoder_ring0.h` / `qctrl_decoder3d_ring0.h` / `qctrl_ring0.c`：Freestanding Pure-GPR 4 色並行校準核＋**實時 2D/3D 旋轉表面碼解碼器（`d = 3, 5, 7` Bitmask-DP MWPM ＋ 3D 時空 Safe-Component BFS ＋ 精確迭代整數 Edmonds' Blossom `k <= 48` ＋ EWMA/CUSUM 漂移監控）**，`0` 浮點/SIMD、`0` 除法、`0` heap、`0` 間接跳躍；校準全掃 ~12 µs（`~178 ns/edge`），2D 解碼 `< 8 ns/rnd`、3D 解碼 `3.9–34.0 ns/rnd`（`Λ_3D(3→5) = 4.02×`、`Λ_3D(5→7) = 5.71×`）並通過 2D/3D 全權重 `≤ (d-1)/2` 窮舉 `0` 邏輯誤判及 `500/500` DP 等價驗證。
  - `qctrl_breakeven.h` / `qctrl_sim40.c`：純 C17 精確 512 維 FWHT `[[9, 1, 3]]` 表面碼驗證、`decode-bench` 與 `decode3d-bench`，輸出 `qctrl/DEMO_REPORT.md` 與 `build/qctrl_ftqc_profile.json`。
- `qcc/`：**QCC v3 通用容錯量子電路編譯器**
  - `.kmb` v2（`qcc_kmb.h`）、OpenQASM 3.0 匯出器（`qcc_qasm.h`，支援 `qcc export-qasm`）、SSA QIR（`qir.h`）、`.fir` QTT 線性閘口（`qir_fir.h`）、E-Graph 重寫 `R1`–`R11`（`qir_rewrite.h`）、`SEARU` 2-Jet 排程與乾淨反計算驗證（`qir_opt.h`、`qir_verify.h`）。
  - `qir_qaoa_mb.h`：宣告式 **QAOA MaxCut-12（Base vs Popcount-LUT vs Wallace 3:2）**、**2D 4×4 多體 Ising Trotter**、**Plaquette LGT 四體微擾** 與 **3-SAT Grover Oracle** 基準生成器，配合 `T1`–`T26` 雙種子自測與 `qcc emit-bench`（同時輸出 6 組 `.kmb` + `.qasm`）。
[redacted historical line]
[redacted historical line]
[redacted historical line]
- `ir/` & [`Qua.lean`](Qua.lean)：`FLOW v10.0.0` 雙軌規格（8 份 `.fasm` + SEARU synthesis + Z3 `QF_BV` equivalence 與 `Qua.lean` bit-exact 核對，維持 0 定理純組態不變量）。
- [`Qua/QeccCliffordT.lean`](Qua/QeccCliffordT.lean)：**Pure-Init Lean 4.36.0 QECC 穩定子 / CWS 與精確環 $\mathbb{Z}[\zeta_8, 1/2]$ Clifford+T 形式化證明模組**（零 Mathlib、`0 sorry`、`0 axiom`、`0 native_decide`、`0 set_option`；通過 `leanchecker` 與批次 `#print axioms` 稽核）：
  - **穩定子中心化子精確碼距**：`[[5,1,3]]`、`[[7,1,3]]`、`[[8,3,3]]`、`[[9,1,3]]`、`[[10,2,3]]`、`[[10,2,4]]`、`[[11,1,5]]`、Dodeca `[[12,0,6]]`（成對對易、滿 `F_2` 秩、中心化子窮舉 / 權重下界與邏輯算符見證）。
  - **超越穩定子界的非加性 CWS 碼**：`((5,6,2))`、`((9,12,3))`、`((10,24,3))` 全體 weight-1 / weight-2 偵錯健全性定理。
  - **精確 $\mathbb{Z}[\zeta_8, 1/2]$ Clifford+T 證明**：`CS` 3-T 恆等與 `T ≤ 2` 跨 241 組 Pauli 旋轉窮舉不可行性（`cs_minT_gt_2_exhaustive`）、`CCZ` / `Toffoli` / `Fredkin` 7-T 與 `RTOF` 4-T 精確矩陣恆等及么正性、以及普遍代數相位多項式下界（`ccz_phase_poly_min7`）。
- [`Qua/WignerMagicTheory.lean`](Qua/WignerMagicTheory.lean)：**Pure-Init Lean 4.36.0 離散 Wigner 函數、魔術態與 Hesse SIC-POVM 模組**（`Theorems W1–W6`：`Z_3 × Z_3` Gross 相點算符、12 個穩定子態非負 Wigner 多胞形、`Strange |S⟩` / `Norrell |N⟩` 嚴格負性、Peres–Mermin 魔方、以及 `|S⟩` 之 Weyl–Heisenberg 軌道構成的 9 元 $\mathbb{Z}[\omega]$ Hesse SIC-POVM，精確飽和 Welch 界並超越實數 Gerzon 界 $9 > 6$）。
- [`Qua/HolographicMagicTheory.lean`](Qua/HolographicMagicTheory.lean)：**Pure-Init Lean 4.36.0 全像深度 × 離散 Wigner 魔術交叉定理模組**（`Theorems H1–H4`：`AME(4,3)` `[[3,1,2]]_3` 完美張量單元與 2-of-3 Clifford 擦除恢復、729→9 Lagrangian 相空間拉回定理與零糾纏指數魔術分離、單分片無洩漏「暗魔術」隱藏與任意遞迴深度 $L$ 之 `9^(internalNodes L)` 守恆負性 / $2^L$ 擦除地平線、以及橫貫 Clifford $S$ 保碼對比非 Clifford $R$ 漏碼暨全窮舉 216 元 $\mathbb{Z}[\omega]^\times$ 對角 Eastin–Knill 禁行定理）。
- [`Qua/FermionicMagicTheory.lean`](Qua/FermionicMagicTheory.lean)：**Pure-Init Lean 4.36.0 費米子 Majorana CAR 與非高斯魔術資源理論模組**（匯入 `Flow.ParityCAR`、`Qua.WignerMagicTheory`、`Info.SuperposOrthML`；證明 Majorana 算符 $\gamma_{2k}, \gamma_{2k+1}$ 之 Clifford 對易/反對易關係 `majorana_even_sq_id`、`majorana_odd_sq_id`、`majorana_anticomm`、二次高斯生成元之奇偶與線性正交可加性守恆、半滿 Hubbard dimer 單態 $|\psi(a,b)\rangle$ 精確四次累積量 $\kappa_4 = \frac{b^2 - a^2}{4(a^2+b^2)}$、`wick4Sq = (a^2 - b^2)^2` 非高斯判據、`hubbard_dimer_nongaussian_iff_interacting`、具體 $(t=1, U=3) \Rightarrow (a,b)=(2,1), E_0=-1$ 見證、以及任意 $t>0, U>0$ 之嚴格非高斯能隙 $E_0 < E_{\text{HF}}$）。
[redacted historical line]
- `kaggle/`：Google Quantum AI — Verifiable Quantum Circuit Compilation 本地工作區。

---

## 常用指令

```bash
make qcc LEAN=false   # 免 Lean 預設建置：.fasm -> SEARU synth -> Z3 equiv -> qcc T1..T23 + emit-bench
make qctrl            # Ring-0 Pure-GPR 稽核 + 純 C17 512 維 Break-Even 戰報
[redacted historical line]
make -C qcc lean-fir  # 驗證 Qua.lean 與 .fasm 位元組完全一致 + 跨 ELE 同源檢驗
make lean-qecc        # 編譯 Qua/QeccCliffordT.lean (-DwarningAsError=true) + leanchecker + 零 sorry/axiom 批次稽核
make clean            # 清除 qcc / pqc / qctrl / kaggle / build 編譯產物
```

---

## CI 驗證範圍

- GitHub Actions CI（`ubuntu-latest` + `macos-latest`）同時驗證 **Zero-Lean 預設管線（`LEAN=false`）**：`qcc`（`T1`–`T23` + `.fasm` + Z3 miter）、`qctrl`（Ring-0 稽核 + `selftest` + `breakeven`）、`pqc` + `ftqc` 閉環報告，以及 `lean-fir`（`Qua.lean` 等價校驗）與 `lean-qecc`（`Qua/QeccCliffordT.lean` + `leanchecker`）。
