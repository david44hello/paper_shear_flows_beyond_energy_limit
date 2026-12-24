-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Kernel

/-!
# The pipe, `m = 1`, `0 ≤ a ≤ 5/2`: the energy form is positive on the kernel of one functional

The numbers were found in floating point, the kernel checks them.
-/

@[expose] public section

namespace ShearStability.Cert.PipeData

open Row

noncomputable def kerWt : Row := (cons 0 0 (cons 0 44040192 nil))

noncomputable def kerForm : Form :=
  .cons 0 0 (cons 712166 0 (cons 0 0 (cons 0 668642 nil))) <|
  .cons 0 2 (cons 1290138 0 (cons 0 0 (cons 0 1155693 nil))) <|
  .cons 0 3 (cons 178483 0 (cons 0 0 (cons 0 203237 nil))) <|
  .cons 0 4 (cons 0 0 (cons 0 654580 (cons 0 0 (cons 646124 0 nil)))) <|
  .cons 0 5 (cons 0 0 (cons 0 138284 (cons 0 0 (cons 146071 0 nil)))) <|
  .cons 0 6 (cons 0 10061098 (cons 0 0 (cons 11492353 0 nil))) <|
  .cons 0 7 (cons 713347 0 (cons 0 0 (cons 0 1204410 nil))) <|
  .cons 1 1 (cons 712166 0 (cons 0 0 (cons 0 668642 nil))) <|
  .cons 1 2 (cons 0 178483 (cons 0 0 (cons 203237 0 nil))) <|
  .cons 1 3 (cons 1290138 0 (cons 0 0 (cons 0 1155693 nil))) <|
  .cons 1 4 (cons 0 0 (cons 138284 0 (cons 0 0 (cons 0 146071 nil)))) <|
  .cons 1 5 (cons 0 0 (cons 0 654580 (cons 0 0 (cons 646124 0 nil)))) <|
  .cons 1 6 (cons 0 713347 (cons 0 0 (cons 1204410 0 nil))) <|
  .cons 1 7 (cons 0 10061098 (cons 0 0 (cons 11492353 0 nil))) <|
  .cons 2 2 (cons 0 673409 (cons 0 0 (cons 2439400 0 nil))) <|
  .cons 2 4 (cons 0 0 (cons 161984 0 (cons 0 0 (cons 0 179960 nil)))) <|
  .cons 2 5 (cons 0 0 (cons 349428 0 (cons 0 0 (cons 0 361681 nil)))) <|
  .cons 2 6 (cons 2116129 0 (cons 0 0 (cons 0 1408316 nil))) <|
  .cons 2 7 (cons 0 1639776 (cons 0 0 (cons 0 4093119 nil))) <|
  .cons 3 3 (cons 0 673409 (cons 0 0 (cons 2439400 0 nil))) <|
  .cons 3 4 (cons 0 0 (cons 0 349428 (cons 0 0 (cons 361681 0 nil)))) <|
  .cons 3 5 (cons 0 0 (cons 161984 0 (cons 0 0 (cons 0 179960 nil)))) <|
  .cons 3 6 (cons 1639776 0 (cons 0 0 (cons 4093119 0 nil))) <|
  .cons 3 7 (cons 2116129 0 (cons 0 0 (cons 0 1408316 nil))) <|
  .cons 4 4 (cons 0 109553 (cons 0 0 (cons 203214 0 nil))) <|
  .cons 4 6 (cons 0 0 (cons 0 354861 (cons 0 0 (cons 1348043 0 nil)))) <|
  .cons 4 7 (cons 0 0 (cons 0 1275726 (cons 0 0 (cons 1072942 0 nil)))) <|
  .cons 5 5 (cons 0 109553 (cons 0 0 (cons 203214 0 nil))) <|
  .cons 5 6 (cons 0 0 (cons 1275726 0 (cons 0 0 (cons 0 1072942 nil)))) <|
  .cons 5 7 (cons 0 0 (cons 0 354861 (cons 0 0 (cons 1348043 0 nil)))) <|
  .cons 6 6 (cons 0 20585513 (cons 0 0 (cons 62449305 0 nil))) <|
  .cons 7 7 (cons 0 20585513 (cons 0 0 (cons 62449305 0 nil))) <|
  .nil

set_option maxHeartbeats 0 in
theorem ker_1 : checkKer 4096 4 0 (cst 0 25) 64 8 [6, 6, 4, 4, 4, 6, 6, 6, 4, 6, 4, 4, 3, 1] kerWt nil nil kerForm = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ker_2 : checkKer 4096 4 10 (cst 75 0) 64 8 [8, 6, 4, 6, 6, 4, 4, 3, 4, 6, 4, 3, 2, 2, 2] kerWt nil nil kerForm = true := by decide +kernel

theorem kerNums : PipeNums 4096 4 (1 / 84) (fun r => -2 * r) (fun _ => 0) (fun _ => 0) kerWt nil nil where
  hκ := by norm_num
  hd := by norm_num
  hν := by norm_num
  wt r := by simp only [kerWt, ev_cons, ev_nil]; push_cast; ring
  sx r := by simp only [ev_nil]; ring
  sp r := by simp only [ev_nil]; ring

/-- **The form on the kernel, `0 ≤ a ≤ 5/2`.** -/
theorem modePosKer_84 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 5 / 2) : ModePosKer (1 / 84) (fun r => -2 * r) (fun _ => 0) (fun _ => 0) a :=
  modePosKer_on (H := 5) kerNums ker_1 ker_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

end ShearStability.Cert.PipeData
