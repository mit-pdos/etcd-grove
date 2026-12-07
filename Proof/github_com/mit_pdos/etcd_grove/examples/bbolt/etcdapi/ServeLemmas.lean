/-
Lean-first (no Rocq counterpart).

A defs module: the lemmas of the server's conversation proofs (`serveSession`, `serve`; W3d).

* `frames_parse`: a whole frame read after the frames of `A`, within the frames of `A'` (comparable
  with `A`, each body shorter than `2 ^ 63`), is the frame of `A'`'s next element (`ans_parse` for any
  encoding: the server parses the checker's requests with it).
* `sessOk_next`: the request after a session's `Begin(w)` and operations is an operation `opOk w`, or
  its end, the last request.
* `sessOps_*`, `commitTxn_sess`, `reqsOk_begin`: a session's operations and the transaction it asks to
  commit.
* `ans_snoc`: the server's next answer `x`, with its `ansFor`, raised in `k.anss`: its `ansOk`, and the
  protocol fact of the frames written with `x`'s (`ansP`), what `send` takes.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode Net
open bbolt (Data BktData BoltEnt bktEnts)

section pure
variable [GooseExts]

/-- **The element after `A`** (see the file header). -/
theorem frames_parse {α : Type} (f : α → List w8) {A A' : List α} {bd : List w8}
    (hcmp : A <+: A' ∨ A' <+: A) (hbd : bd.length < 2 ^ 63) (hb : ∀ x ∈ A', (f x).length < 2 ^ 63)
    (h : frames (A.map f) ++ frame bd <+: frames (A'.map f)) :
    ∃ x, A'[A.length]? = some x ∧ bd = f x ∧ A ++ [x] <+: A' := by
  rcases hcmp with ⟨rest, rfl⟩ | hle
  · rw [List.map_append, frames_append, List.prefix_append_right_inj] at h
    cases rest with
    | nil =>
      have := h.length_le
      simp [frames, frame_length'] at this
    | cons y r =>
      refine ⟨y, by simp, ?_, ⟨r, by simp⟩⟩
      have h' : frame bd <+: frame (f y) ++ frames (r.map f) := by
        simpa [frames] using h
      exact frame_prefix_app hbd (hb y (by simp)) h'
  · exfalso
    obtain ⟨rest, rfl⟩ := hle
    have h1 := h.length_le
    rw [List.map_append, frames_append] at h1
    simp only [List.length_append, frame_length'] at h1
    omega

theorem reqsOk_begin (w : Bool) (rest : List Req) : reqsOk (Req.begin w :: rest) ↔ sessOk w rest := by
  cases rest <;> simp [reqsOk]

/-- **The request after a session's operations** (see the file header). -/
theorem sessOk_next (w : Bool) : ∀ (ops : List EOp) (y : Req) (more : List Req),
    sessOk w (ops.map Req.op ++ y :: more) →
    (∃ o, y = .op o ∧ opOk w o) ∨ (∃ c, y = .fin c ∧ more = [])
  | [], y, more, h => by
    simp only [List.map_nil, List.nil_append] at h
    cases y with
    | op o => exact Or.inl ⟨o, rfl, h.1⟩
    | fin c =>
      cases more with
      | nil => exact Or.inr ⟨c, rfl, rfl⟩
      | cons m ms => simp [sessOk] at h
    | _ => simp [sessOk] at h
  | o :: ops, y, more, h => by
    simp only [List.map_cons, List.cons_append, sessOk] at h
    exact sessOk_next w ops y more h.2

theorem sessOps_append (a b : List Req) : sessOps (a ++ b) = sessOps a ++ sessOps b := by
  simp [sessOps, List.filterMap_append]

theorem sessOps_map (ops : List EOp) : sessOps (ops.map Req.op) = ops := by
  induction ops with
  | nil => rfl
  | cons o ops ih =>
    rw [List.map_cons, show Req.op o :: ops.map Req.op = [Req.op o] ++ ops.map Req.op from rfl,
      sessOps_append, ih]
    rfl

theorem sessOps_sess (w : Bool) (ops : List EOp) (xs : List Req) :
    sessOps (Req.begin w :: ops.map Req.op ++ xs) = ops ++ sessOps xs := by
  rw [show Req.begin w :: ops.map Req.op ++ xs = [Req.begin w] ++ ops.map Req.op ++ xs from rfl,
    sessOps_append, sessOps_append, sessOps_map]
  simp [sessOps]

theorem commitTxn_sess (ops : List EOp) :
    commitTxn (Req.begin true :: (ops.map Req.op ++ [Req.fin true])) = some ⟨true, ops, true⟩ := by
  have h1 : (ops.map Req.op ++ [Req.fin true]).getLast? = some (Req.fin true) :=
    List.getLast?_concat ..
  have h2 : sessOps (ops.map Req.op ++ [Req.fin true]) = ops := by
    rw [sessOps_append, sessOps_map]; simp [sessOps]
  simp only [commitTxn, h1, h2]

/-- The last result of a session's operations after one more, `o`. -/
theorem runOpsA_snoc_last (B : Data) (w : Bool) (ops : List EOp) (o : EOp) :
    (runOpsA B w (ops ++ [o])).2.getLast? = some (applyA (runOpsA B w ops).1 w o).2 := by
  rw [runOpsA_snoc]; simp

end pure

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- **The server's next answer** (see the file header). -/
theorem ans_snoc (cn : Nat) (γs : SlotNames) (k : ConvNames) (A : List Ans) (x : Ans)
    (rs : List Req) (r : Req)
    (hA : ∀ y ∈ A, (encAns y).length < 2 ^ 63) (hx : (encAns x).length < 2 ^ 63)
    (hr : rs[A.length]? = some r) :
    ⊢ depSlotOf (Gg := hG.goose_globalGS) cn γs k -∗ monoListAuthOwn k.anss 1 A -∗
      ([∗list] i ↦ y ∈ A, ansOk (GF := GF) k i y) -∗ monoListLbOwn k.reqs rs -∗
      □ ansFor (GF := GF) k rs A.length r x ==∗
      monoListAuthOwn k.anss 1 (A ++ [x]) ∗ ([∗list] i ↦ y ∈ A ++ [x], ansOk (GF := GF) k i y) ∗
      □ ansP (GF := GF) cn (frames (A.map encAns) ++ frame (encAns x)) := by
  iintro #Hof Hauth #Hoks #Hlb #Hfor
  imod monoListAuthOwn_update_app [x] $$ Hauth with ⟨Hauth, #Halb⟩
  ihave #Hx : ansOk (GF := GF) k A.length x $$ []
  · unfold ansOk
    iexists rs, r
    iframe Hlb Hfor
    ipureintro; exact hr
  imodintro
  iframe Hauth
  isplitr
  · iapply BigSepL.bigSepL_snoc.2
    iframe Hoks Hx
  imodintro
  unfold ansP
  iexists γs, k, A ++ [x]
  iframe Hof Halb
  isplitr
  · ipureintro
    refine ⟨by rw [List.map_append, List.map_singleton, frames_snoc], fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact hA y hy
    · rw [List.mem_singleton.1 hy]; exact hx
  iapply BigSepL.bigSepL_snoc.2
  iframe Hoks Hx

/-- `ans_snoc` with the answer's protocol fact under its bound (what `answer` takes; #88 7455642414). -/
theorem ans_snoc_if (cn : Nat) (γs : SlotNames) (k : ConvNames) (A : List Ans) (x : Ans)
    (rs : List Req) (r : Req)
    (hA : ∀ y ∈ A, (encAns y).length < 2 ^ 63) (hr : rs[A.length]? = some r) :
    ⊢ depSlotOf (Gg := hG.goose_globalGS) cn γs k -∗ monoListAuthOwn k.anss 1 A -∗
      ([∗list] i ↦ y ∈ A, ansOk (GF := GF) k i y) -∗ monoListLbOwn k.reqs rs -∗
      □ ansFor (GF := GF) k rs A.length r x ==∗
      monoListAuthOwn k.anss 1 (A ++ [x]) ∗ ([∗list] i ↦ y ∈ A ++ [x], ansOk (GF := GF) k i y) ∗
      (⌜(encAns x).length < 2 ^ 63⌝ → □ ansP (GF := GF) cn (frames (A.map encAns) ++ frame (encAns x))) := by
  iintro #Hof Hauth #Hoks #Hlb #Hfor
  imod monoListAuthOwn_update_app [x] $$ Hauth with ⟨Hauth, #Halb⟩
  ihave #Hx : ansOk (GF := GF) k A.length x $$ []
  · unfold ansOk
    iexists rs, r
    iframe Hlb Hfor
    ipureintro; exact hr
  imodintro
  iframe Hauth
  isplitr
  · iapply BigSepL.bigSepL_snoc.2
    iframe Hoks Hx
  iintro %hx
  imodintro
  unfold ansP
  iexists γs, k, A ++ [x]
  iframe Hof Halb
  isplitr
  · ipureintro
    refine ⟨by rw [List.map_append, List.map_singleton, frames_snoc], fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact hA y hy
    · rw [List.mem_singleton.1 hy]; exact hx
  iapply BigSepL.bigSepL_snoc.2
  iframe Hoks Hx

/-- `sendTok_connIs`, keeping the token (for the deferred `Close`). -/
theorem sendTok_connIs_keep (cn : Nat) (s : Bool) (P : Proto GF) (W : List w8) :
    sendTok (Gg := hG.goose_globalGS) cn s P W ⊢
      sendTok (Gg := hG.goose_globalGS) cn s P W ∗ connIs (Gg := hG.goose_globalGS) cn := by
  unfold sendTok
  iintro ⟨%γ, %Pd, %Pa, #Hh, %hP, Hw⟩
  isplitl [Hw]
  · iexists γ, Pd, Pa
    iframe Hh Hw
    ipureintro; exact hP
  unfold connH connIs
  icases Hh with ⟨#He, #Hr, -⟩
  iexists γ
  iframe He Hr

theorem convReady_slotReady : SlotReady convReady :=
  ⟨fun _ _ ⟨b, hb⟩ h => ⟨b, hb.trans h⟩⟩

/-- The levels `serveSession` gives back: a writable session's level 1 (kept), or a read-only
session's (its transaction's reader slot, back from `Rollback`); levels 2 and up. -/
theorem serve_levels {P : IProp GF} (tok : Tok) (w rw : Bool) (lvl : Nat) (hrw : rw = w) (hl : lvl = 1)
    (h3 : 3 ≤ threadBound GF) :
    (if w then iprop(lpC (GF := GF) tok ∗ levelTok 1) else emp) ∗
      (if rw then P else levelTok lvl) ∗ levelTok 2 ∗ threadTokFrom (2 + 1) ⊢
      threadTokFrom (GF := GF) 1 := by
  iintro ⟨Hw, Hlv, H2, H3⟩
  subst hrw hl
  iapply (threadTokFrom_succ 1 (by omega)).2
  isplitl [Hw Hlv]
  · cases rw
    · isimp only [Bool.false_eq_true, ↓reduceIte] at Hlv
      iexact Hlv
    · isimp only [↓reduceIte] at Hw
      icases Hw with ⟨-, H1⟩
      iclear Hlv
      iexact H1
  iapply (threadTokFrom_succ 2 (by omega)).2
  iframe H2 H3

end iris

end bbolt_etcdapi
end EtcdGrove
end Perennial
