/-
Lean-first (no Rocq counterpart).

# k8s-dist K10-12: `Do`'s post at the store's service gives `storeDoOk`'s (K10-9's chain, item 4)

`storeDoOk`'s post, for the input `x` committed at `oc`, is `ansPost c g0 x oc so.Out' so.Compacted'` of the returned
`StoreOut` `so` (and `threadTok`). `Do.spec_svc` at `storeSvc (storeUpdD …)` returns either

- a known answer `o : SOut` the dialer decoded (`ovRcv v o`: `so`'s plain fields and flag are `o`'s) with the far side's
  post at the committed answer `oc` (`srvOk x oc o`, a parameter of `storeUpdD`); the server side gives
  `srvAnsOk c g0 x oc o` of it (hypothesis `Hsrv` of the chain): a Go output `y` with `o`'s plain fields whose step
  is `oc`'s, `k8setcd3S`'s `ioOk` and the five facts of `y` (`srvAnsOk_of_serve`: `Serve.spec`'s post at `y`, the far
  side's description of `o` and the `Compacted` provenance, `Serve.spec`'s `rawCompOk`, give it). `storeDo_post_known`: the facts move from `y` to
  `so.Out'` by their equal plain fields (`ansPost_plain`; the step through `decOp_box`, `storeIoOk` through
  `storeIoOk_of_k8s`);
- or an unknown one, lintest committed at `ou x := boxOut (unkSO x).Out'` by `pendD_choice` (its side conditions:
  `unkSO_choiceW`, `unkSO_choiceR`): `Unknown(in)`'s value (`unkSO_post`: every fact holds of it) or a decoded
  `IsUnknown` answer with the facts `factsOf x o` of the read's update with no result, of which the server side gives
  `soFacts c g0 x (ou x) o` (hypothesis `Hunk`). `storeDo_post_unk`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.PendD
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunStoreDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreWire

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProofMode k8s k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)
open github_com.mit_pdos.etcd_grove.examples.k8s.dist (StoreOut)

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- Two Go outputs with the same model answer have equal plain values. -/
theorem ofOut_plain {y y' : Output} {cp cp' : Bool} (h : SOut.ofOut y cp = SOut.ofOut y' cp') :
    plainOut y = plainOut y' := by
  rw [plainOut_eq_iff]
  simp only [SOut.ofOut, SOut.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

/-- A property of the plain fields moves between outputs with equal plain values. -/
theorem of_plain {P : Output → Prop} (hP : ∀ z, P (plainOut z) = P z) {y y' : Output}
    (h : plainOut y = plainOut y') (hy : P y) : P y' := by
  rw [← hP y', ← h, hP y]; exact hy

include sem package_sem in
/-- The model's step reads an output's plain value. -/
theorem step_plain (g0 : HSt) (s : linkv.PSet HSt Input) (x : Input) {y y' : Output}
    (h : plainOut y = plainOut y') :
    (pMF g0 decOp).step s (boxIn x, boxOut y) = (pMF g0 decOp).step s (boxIn x, boxOut y') := by
  rw [pMF_step g0 decOp s _ x _ (decOp_box (sem := sem) (package_sem := package_sem) x y), pMF_step g0 decOp s _ x _ (decOp_box (sem := sem) (package_sem := package_sem) x y'), h]

/-- What lintest commits when `Do` answers no known output: `Unknown(in)`'s output. -/
abbrev ouOf (x : Input) : GoInterface := boxOut (unkSO x).Out'

include sem package_sem in
/-- `pendD_choice`'s write side condition at `ouOf x`. -/
theorem unkSO_choiceW (x : Input) (hw : isWriteL x = true) :
    decOp (boxIn x, ouOf x) = some (x, .err) := by
  have h5 : x.Kind' ≠ W64 5 := by
    intro h; simp only [isWriteL, h] at hw; revert hw; decide
  rw [decOp_box (sem := sem) (package_sem := package_sem)]
  simp only [unkSO, h5, ite_false, ansOf, plainOut, ite_true]

include sem package_sem in
/-- `pendD_choice`'s read side condition at `ouOf x`: a non-watch's error keeps every configuration (`errR`), a
failed watch's observation too (`watchOkL` of a failed watch). -/
theorem unkSO_choiceR (g0 : HSt) (x : Input) (hw : isWriteL x = false) :
    ∃ a, decOp (boxIn x, ouOf x) = some (x, a) ∧ ∀ c, linkv.PStep (kSpec g0) c x a c := by
  rw [decOp_box (sem := sem) (package_sem := package_sem)]
  by_cases h5 : x.Kind' = W64 5
  · refine ⟨_, rfl, fun c => ?_⟩
    have ha : ansOf (plainOut (unkSO x).Out') = .ok (plainOut (unkSO x).Out') := by
      simp only [unkSO, h5, ite_true, ansOf]
      rw [show (zero_val Output).Err' = W64 0 from rfl]; rfl
    rw [ha]
    exact .obs c x _ (by simp only [h5, decide_true])
      (by simp only [watchOkL, unkSO, h5, ite_true, Bool.true_or])
  · refine ⟨.err, ?_, pstep_errR_all hw h5⟩
    simp only [unkSO, h5, ite_false, ansOf, plainOut, ite_true]

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- **`storeDoOk`'s facts of an answer** `y` with the flag `cp`, for the input `x` committed at `oc` (its post but
the value and `threadTok`). -/
def ansPost (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (y : Output) (cp : Bool) :
    IProp GF :=
  iprop(⌜∀ s, (pMF g0 decOp).step s (boxIn x, boxOut y) = (pMF g0 decOp).step s (boxIn x, oc)⌝ ∗
    ⌜storeIoOk g0 x y⌝ ∗
    ⌜OutRevsBelow storeRevBound x y⌝ ∗
    ⌜x.Kind' = W64 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗
    ⌜cp = true → pastReadPubL x = true ∨ pinnedReadL x = true⌝ ∗
    (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL y)))

/-- **The facts of a model answer** `o`: some Go output with `o`'s plain fields has them (with `o`'s flag). -/
def soFacts (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) : IProp GF :=
  iprop(∃ y : Output, ⌜SOut.ofOut y o.Compacted = o⌝ ∗ ansPost c g0 x oc y o.Compacted)

/-- **What the server side gives of the committed answer** (the form of `Serve`'s post, the hypothesis `Hsrv` on
`storeUpdD`'s `srvOk`): the far side's Go output `y`, with `o`'s plain fields, whose step the model cannot tell from
the committed answer `oc`'s (K10-29: `Serve.spec` gives this, not `oc = boxOut y`), with `k8setcd3S`'s `ioOk` and the
other facts of `storeDoOk`'s post. -/
def srvAnsOk (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) : IProp GF :=
  iprop(∃ y : Output, ⌜SOut.ofOut y o.Compacted = o⌝ ∗
    ⌜∀ s, (pMF g0 decOp).step s (boxIn x, boxOut y) = (pMF g0 decOp).step s (boxIn x, oc)⌝ ∗
    (k8setcd3S (GF := GF) g0).ioOk (boxIn x) (boxOut y) ∗
    ⌜x.Kind' ≠ W64 5 → y.WFailed' = false⌝ ∗
    ⌜OutRevsBelow storeRevBound x y⌝ ∗
    ⌜x.Kind' = W64 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗
    ⌜o.Compacted = true → pastReadPubL x = true ∨ pinnedReadL x = true⌝ ∗
    (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL y)))

/-- **The server side's heap-free facts** (K12b-30, R1): `srvAnsOk` with `k8setcd3S`'s `ioOk` (points-to facts on the
far side's heap) weakened to `storeIoOk`: what the store service's slot update carries (`storeUpdLate`), so that the
registered service reads no machine's memory. `soFacts` and the unary-answer fact (`Hunk` needs it). -/
def srvFacts (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) : IProp GF :=
  iprop(∃ y : Output, ⌜SOut.ofOut y o.Compacted = o⌝ ∗ ⌜x.Kind' ≠ W64 5 → y.WFailed' = false⌝ ∗
    ansPost c g0 x oc y o.Compacted)

/-- **`Serve.spec`'s post gives the server side's facts** (K10-29): its conjuncts at the far side's output `y` (the
step at the committed `oc`, `ioOk`, the 200-event cap, `OutRevsBelow (2 ^ 61)`, the cache fact), the far side's
description of the model answer `o` (`storeSvc`'s `ovAt`: `SOut.ofOut y o.Compacted = o`) and the `Compacted`
provenance (`Serve.spec`'s `rawCompOk` at `o.Compacted`, K10-41) give `srvAnsOk`. -/
theorem srvAnsOk_of_serve (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) (y : Output)
    (hy : SOut.ofOut y o.Compacted = o) :
    ⌜∀ s, (pMF g0 decOp).step s (boxIn x, boxOut y) = (pMF g0 decOp).step s (boxIn x, oc)⌝ ∗
      (k8setcd3S (GF := GF) g0).ioOk (boxIn x) (boxOut y) ∗
      ⌜x.Kind' = W64 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗
      ⌜x.Kind' ≠ W64 5 → y.WFailed' = false⌝ ∗ ⌜OutRevsBelow (2 ^ 61) x y⌝ ∗
      rawCompOk x y.Raw' o.Compacted ∗
      (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL y)) ⊢
    srvAnsOk c g0 x oc o := by
  unfold srvAnsOk
  iintro ⟨%hs, Hio, %hcap, %hwf, %hrb, Hrc, Hc⟩
  iunfold rawCompOk at Hrc
  icases Hrc with ⟨%hcp, -⟩
  iexists y
  isplitr
  · ipureintro; exact hy
  isplitr
  · ipureintro; exact hs
  isplitl [Hio]
  · iexact Hio
  isplitr
  · ipureintro; exact hwf
  isplitr
  · ipureintro; exact hrb
  isplitr
  · ipureintro; exact hcap
  isplitr
  · ipureintro; exact hcp
  iexact Hc

/-- The facts move between outputs with equal plain values. -/
theorem ansPost_plain (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) {y y' : Output}
    (cp : Bool) (h : plainOut y = plainOut y') :
    ansPost c g0 x oc y cp ⊢ ansPost c g0 x oc y' cp := by
  unfold ansPost
  iintro ⟨%hs, %hio, %hrb, %hcap, %hcp, Hc⟩
  isplitr
  · ipureintro; intro s; rw [← step_plain (hG := hG) g0 s x h]; exact hs s
  isplitr
  · ipureintro; exact of_plain (P := fun z => storeIoOk g0 x z) (fun _ => rfl) h hio
  isplitr
  · ipureintro; exact of_plain (P := fun z => OutRevsBelow storeRevBound x z) (fun _ => rfl) h hrb
  isplitr
  · ipureintro
    exact of_plain (P := fun z => x.Kind' = W64 5 → z.WFailed' = false →
      ((decWEventsL z.WEvents').getD []).length ≤ 200) (fun _ => rfl) h hcap
  isplitr
  · ipureintro; exact hcp
  iintro %hp
  have hob : objOfL y = objOfL y' := by
    have e : objOfL (plainOut y) = objOfL (plainOut y') := by rw [h]
    exact e
  rw [← hob]
  iapply Hc
  ipureintro
  exact of_plain (P := fun z => x.Kind' ≠ W64 5 ∧ z.Err' = W64 0 ∧ z.Name' ≠ []) (fun _ => rfl) h.symm hp

/-- The facts of a model answer hold of every Go output that has it. -/
theorem soFacts_out (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) (y : Output)
    (cp : Bool) (h : SOut.ofOut y cp = o) :
    soFacts c g0 x oc o ⊢ ansPost c g0 x oc y cp := by
  unfold soFacts
  subst h
  show iprop(∃ y0 : Output, ⌜SOut.ofOut y0 cp = SOut.ofOut y cp⌝ ∗ ansPost c g0 x oc y0 cp) ⊢ _
  iintro ⟨%y0, %h0, H⟩
  iapply ansPost_plain c g0 x oc cp (ofOut_plain h0)
  iexact H

/-- The server side's facts are a model answer's (`storeIoOk` by `storeIoOk_of_k8s`). -/
theorem srvAnsOk_soFacts (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) :
    srvAnsOk c g0 x oc o ⊢ soFacts c g0 x oc o := by
  unfold srvAnsOk soFacts ansPost
  iintro ⟨%y, %hy, %hs, Hio, -, %hrb, %hcap, %hcp, Hc⟩
  ihave %hio := storeIoOk_of_k8s (GF := GF) g0 x y $$ Hio
  iexists y
  iframe Hc
  ipureintro
  exact ⟨hy, hs, hio, hrb, hcap, hcp⟩

/-- The server side's facts give its heap-free ones (`storeIoOk` by `storeIoOk_of_k8s`). -/
theorem srvAnsOk_srvFacts (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) :
    srvAnsOk c g0 x oc o ⊢ srvFacts c g0 x oc o := by
  unfold srvAnsOk srvFacts ansPost
  iintro ⟨%y, %hy, %hs, Hio, %hwf, %hrb, %hcap, %hcp, Hc⟩
  ihave %hio := storeIoOk_of_k8s (GF := GF) g0 x y $$ Hio
  iexists y
  iframe Hc
  ipureintro
  exact ⟨hy, hwf, hs, hio, hrb, hcap, hcp⟩

/-- The heap-free facts are a model answer's. -/
theorem srvFacts_soFacts (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) :
    srvFacts c g0 x oc o ⊢ soFacts c g0 x oc o := by
  unfold srvFacts soFacts
  iintro ⟨%y, %hy, -, H⟩
  iexists y
  iframe H
  ipureintro; exact hy

/-- For a watch, the model cannot tell two failed watches' answers apart: it observes them at every
configuration (`watchOkL` passes a failed watch) and moves nowhere. -/
theorem pstep_watch_failed {g0 : HSt} {c c₁ : linkv.PCfg HSt Input} {x : Input} {p q : Output}
    (hk : x.Kind' = W64 5) (hq : q.WFailed' = true)
    (h : linkv.PStep (kSpec g0) c x (.ok p) c₁) : linkv.PStep (kSpec g0) c x (.ok q) c₁ := by
  cases h
  · rename_i ho; simp [kSpec, hk] at ho
  · rename_i hob _; exact .obs c x q hob (by simp [kSpec, watchOkL, hq])

include sem package_sem in
/-- **The unknown answer's step** (K10-30): a failed watch's answer (not an `EOther` error), or a unary call's
`EOther` error, is stepped by the model as the unknown answer `ouOf x` is. -/
theorem step_ouOf (g0 : HSt) (s : linkv.PSet HSt Input) (x : Input) (y : Output)
    (h : (x.Kind' = W64 5 ∧ y.WFailed' = true ∧ y.Err' ≠ W64 4) ∨ (x.Kind' ≠ W64 5 ∧ y.Err' = W64 4)) :
    (pMF g0 decOp).step s (boxIn x, boxOut y) = (pMF g0 decOp).step s (boxIn x, ouOf x) := by
  rw [pMF_step g0 decOp s _ x _ (decOp_box (sem := sem) (package_sem := package_sem) x y), pMF_step g0 decOp s _ x _ (decOp_box (sem := sem) (package_sem := package_sem) x _)]
  rcases h with ⟨hk, hf, he⟩ | ⟨hk, he⟩
  · have hu : unkSO x = ⟨{ (zero_val Output) with WFailed' := true }, false⟩ := by
      simp only [unkSO, hk, ite_true]
    have ha : ansOf (plainOut y) = .ok (plainOut y) := by simp only [ansOf, plainOut, if_neg he]
    have hb : ansOf (plainOut (unkSO x).Out') = .ok (plainOut (unkSO x).Out') := by
      simp only [unkSO, hk, ite_true, ansOf]
      rw [show (zero_val Output).Err' = W64 0 from rfl]; rfl
    have hfp : fpost g0 s x (.ok (plainOut y)) = fpost g0 s x (.ok (plainOut (unkSO x).Out')) := by
      funext c'
      apply propext
      constructor
      · rintro ⟨c₀, c, c₁, h1, h2, h3, h4, h5⟩
        exact ⟨c₀, c, c₁, h1, h2, h3, pstep_watch_failed hk (by rw [hu]) h4, h5⟩
      · rintro ⟨c₀, c, c₁, h1, h2, h3, h4, h5⟩
        exact ⟨c₀, c, c₁, h1, h2, h3, pstep_watch_failed hk hf h4, h5⟩
    rw [ha, hb]
    simp only [pSeqF]
    rw [hfp]
  · have hu : unkSO x = ⟨{ (zero_val Output) with Err' := W64 4 }, false⟩ := by
      simp only [unkSO, hk, ite_false]
    rw [hu]
    simp only [ansOf, plainOut, he, ite_true]

/-- **The server side's facts of an unknown answer are the unknown answer's** (K10-30: `Hunk` for
`factsOf x o := ∃ oc, srvAnsOk c g0 x oc o`): a decoded `IsUnknown` answer is a failed watch's (a watch never
answers `EOther`, `storeIoOk`) or a unary call's `EOther` error (a unary answer is never a failed watch's,
`Serve.spec`'s post), and the model steps either as it steps `ouOf x` (`step_ouOf`). -/
theorem srvAnsOk_unk (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) :
    srvAnsOk c g0 x oc o ⊢ ⌜SOut.isUnk o = true⌝ -∗ soFacts c g0 x (ouOf x) o := by
  unfold srvAnsOk soFacts ansPost
  iintro ⟨%y, %hy, -, Hio, %hwf, %hrb, %hcap, %hcp, Hc⟩ %hu
  ihave %hio := storeIoOk_of_k8s (GF := GF) g0 x y $$ Hio
  iexists y
  iframe Hc
  ipureintro
  refine ⟨hy, fun s => step_ouOf (sem := sem) (package_sem := package_sem) g0 s x y ?_, hio, hrb, hcap, hcp⟩
  have hu' : Bool.or (y.Err' == W64 4) y.WFailed' = true := by
    rw [← hy] at hu; exact hu
  have hu2 : y.Err' = W64 4 ∨ y.WFailed' = true := by simpa using hu'
  by_cases hk : x.Kind' = W64 5
  · have he := (hio.1 hk).1
    exact Or.inl ⟨hk, hu2.resolve_left he, he⟩
  · exact Or.inr ⟨hk, hu2.resolve_right (by rw [hwf hk]; decide)⟩

/-- `srvAnsOk_unk` for the heap-free facts (`Hunk` of the late service's `factsOf x o := ∃ oc, srvFacts c g0 x oc o`). -/
theorem srvFacts_unk (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) :
    srvFacts c g0 x oc o ⊢ ⌜SOut.isUnk o = true⌝ -∗ soFacts c g0 x (ouOf x) o := by
  unfold srvFacts soFacts ansPost
  iintro ⟨%y, %hy, %hwf, %hs, %hio, %hrb, %hcap, %hcp, Hc⟩ %hu
  iexists y
  iframe Hc
  ipureintro
  refine ⟨hy, fun s => step_ouOf (sem := sem) (package_sem := package_sem) g0 s x y ?_, hio, hrb, hcap, hcp⟩
  have hu' : Bool.or (y.Err' == W64 4) y.WFailed' = true := by
    rw [← hy] at hu; exact hu
  have hu2 : y.Err' = W64 4 ∨ y.WFailed' = true := by simpa using hu'
  by_cases hk : x.Kind' = W64 5
  · have he := (hio.1 hk).1
    exact Or.inl ⟨hk, hu2.resolve_left he, he⟩
  · exact Or.inr ⟨hk, hu2.resolve_right (by rw [hwf hk]; decide)⟩

/-- **`Unknown(in)`'s output has every fact**, committed as itself. -/
theorem unkSO_post (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (hg : GenInA x ∧ FloorOk g0.st.rv x) :
    ⊢ ansPost c g0 x (ouOf x) (unkSO x).Out' (unkSO x).Compacted' := by
  unfold ansPost
  have eErr : (zero_val Output).Err' = W64 0 := rfl
  have eRV : (zero_val Output).RV' = W64 0 := rfl
  have eErrRV : (zero_val Output).ErrRV' = W64 0 := rfl
  have eLRV : (zero_val Output).ListRV' = W64 0 := rfl
  have eMsg : (zero_val Output).ErrMsg' = [] := rfl
  by_cases h5 : x.Kind' = W64 5
  · have hu : unkSO x = ⟨{ (zero_val Output) with WFailed' := true }, false⟩ := by
      simp only [unkSO, h5, ite_true]
    have hpar : ∀ n, parseRVD x.MinRV' = some n → uint.Z n < 2 ^ 63 := by
      rcases hg.1 with hgi | ⟨-, -, hsk, hns⟩
      · exfalso
        obtain ⟨-, hk, -⟩ := hgi
        rw [h5] at hk; revert hk; decide
      · intro n hn
        cases hs : x.Skip'
        · obtain ⟨-, -, -, m, hm, hlt, -⟩ := hns hs
          rw [hm] at hn; cases hn; word
        · rw [hsk hs, show parseRVD ([] : GoString) = some 0 by simp [parseRVD]] at hn; cases hn; word
    isplitr
    · ipureintro; intro s; rfl
    rw [hu]
    isplitr
    · ipureintro
      refine ⟨fun _ => ⟨?_, hpar⟩, hg⟩
      show (zero_val Output).Err' ≠ W64 4
      rw [eErr]; decide
    isplitr
    · ipureintro
      refine ⟨?_, fun _ hf => ?_, fun hk => absurd h5 hk⟩
      · show uint.nat (zero_val Output).RV' < storeRevBound
        rw [eRV]; decide
      · cases (hf : true = false)
    isplitr
    · ipureintro; intro _ hf; cases (hf : true = false)
    isplitr
    · ipureintro; intro hf; cases (hf : false = true)
    iintro %hp
    exact absurd h5 hp.1
  · have hu : unkSO x = ⟨{ (zero_val Output) with Err' := W64 4 }, false⟩ := by
      simp only [unkSO, h5, ite_false]
    isplitr
    · ipureintro; intro s; rfl
    rw [hu]
    isplitr
    · ipureintro; exact ⟨fun hk => absurd hk h5, hg⟩
    isplitr
    · ipureintro
      refine ⟨?_, fun hk => absurd hk h5, fun _ => ⟨?_, ?_, fun _ he => ?_, fun o hm _ => ?_, ?_, fun _ he => ?_⟩⟩
      · show uint.nat (zero_val Output).RV' < storeRevBound
        rw [eRV]; decide
      · show uint.nat (zero_val Output).ErrRV' < storeRevBound
        rw [eErrRV]; decide
      · show uint.nat (zero_val Output).ListRV' < storeRevBound
        rw [eLRV]; decide
      · exact absurd he (by decide : ¬ (W64 4 : w64) = W64 0)
      · exfalso
        have hm' : ([] : GoString) = preMsgL x o := by rw [← eMsg]; exact hm
        unfold preMsgL at hm'
        split at hm' <;> simp at hm'
      · show uint.nat (rvOfMsgL (zero_val Output).ErrMsg') < storeRevBound
        rw [eMsg]
        simp only [rvOfMsgL, rvFindL, List.length_nil, List.range_zero, List.find?_nil, ite_self]
        decide
      · exact absurd he (by decide : ¬ (W64 4 : w64) = W64 0)
    isplitr
    · ipureintro; intro hk; exact absurd hk h5
    isplitr
    · ipureintro; intro hf; cases (hf : false = true)
    iintro %hp
    exfalso
    exact (by decide : ¬ (W64 4 : w64) = W64 0) hp.2.1

/-- **`Do`'s known post gives `storeDoOk`'s** (K10-9's chain, item 4): the server side's facts at the committed
answer `oc` (`soFacts`, from `srvOk` by `Hsrv`), and the decoded `StoreOut` (`ovRcv`), give the facts of the
returned output. -/
theorem storeDo_post_known (upd : Input → (SOut → IProp GF) → IProp GF) (c : StoreCfg GF DObj) (g0 : HSt)
    (x : Input) (oc v : GoInterface) (o : SOut) :
    soFacts c g0 x oc o ∗ (storeSvc upd).ovRcv v o ⊢
      ∃ so : StoreOut, ⌜v = interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOut.ty #so⌝ ∗
        ansPost c g0 x oc so.Out' so.Compacted' := by
  iintro ⟨Hf, Hv⟩
  dsimp only [storeSvc]
  icases Hv with ⟨%so, %hv, %hso⟩
  iexists so
  isplitr
  · ipureintro; exact hv
  iapply soFacts_out c g0 x oc o so.Out' so.Compacted' hso
  iexact Hf

/-- **`Do`'s unknown post gives `storeDoOk`'s** (K10-9's chain, item 4), lintest committed at `ouOf x` by
`pendD_choice`: `Unknown(in)`'s value (`unkSO_post`), or a decoded `IsUnknown` answer with the facts at `ouOf x`
that the server side gives of `factsOf x o` (`Hunk`). -/
theorem storeDo_post_unk (upd : Input → (SOut → IProp GF) → IProp GF) (c : StoreCfg GF DObj) (g0 : HSt)
    (factsOf : Input → SOut → IProp GF)
    (Hunk : ∀ x o, factsOf x o ⊢ ⌜SOut.isUnk o = true⌝ -∗ soFacts c g0 x (ouOf x) o)
    (x : Input) (v : GoInterface) (hg : GenInA x ∧ FloorOk g0.st.rv x) :
    (⌜(storeSvc upd).unkOut x v⌝ ∨ (storeSvc upd).unkRcv x v ∨
        ∃ o, (storeSvc upd).ovRcv v o ∗ ⌜(storeSvc upd).isUnk o = true⌝ ∗ factsOf x o) ⊢
      ∃ so : StoreOut, ⌜v = interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOut.ty #so⌝ ∗
        ansPost c g0 x (ouOf x) so.Out' so.Compacted' := by
  dsimp only [storeSvc]
  iintro (%hv | %hv | ⟨%o, ⟨%so, %hv, %hso⟩, %hu, Hf⟩)
  · iexists unkSO x
    isplitr
    · ipureintro; exact hv
    iapply unkSO_post c g0 x hg
  · exact hv.elim
  · iexists so
    isplitr
    · ipureintro; exact hv
    ihave Hf := Hunk x o $$ Hf %hu
    iapply soFacts_out c g0 x (ouOf x) o so.Out' so.Compacted' hso
    iexact Hf

end defs

end k8s_dist
end EtcdGrove
end Perennial
