/-
(bootstrap restart S6, 2026-12-03, P3's inputs: `notes/bootstrap-restart-s6.md`) **A torn restart's revival take, from the
crash contract's snapshot directory** (defs): the image law (`srvImageM_meta`: a `.snap.db`'s image gives its meta keys
at its index and its stored pair committed, as `NewServerR.lean`'s second case reads them inline) and the take
(`srvSnapTake`: with the directory's handle at the member's images and removal counter, and the counter's authority at
most `k + 1`, the `.snap.db` of a saved index `j` above `k` is taken, `snapDir_take` sealed with `snapRmM_take`), in the
form `bootstrapBackend.specRestartAt`'s revival take has. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The image law**: the image certificate of index `j` and data `D` (in either auth mode) gives `D`'s meta keys at
`j` with its stored term, and the stored pair committed (or `j = 0`). -/
theorem srvImageM_meta (on : Bool) (γ : SrvRaft) (j : w64) (D : backend.Data) :
    srvImageM (GF := GF) on γ j D ⊢
      ⌜metaIs D (j, metaTermOf D)⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair γ.cl j (metaTermOf D)) := by
  cases on
  · simp only [srvImageM]
    unfold srvImage dbImage
    iintro ⟨⟨%γk, -, %A, %u, -, %hp, -⟩, #Hp⟩
    have hI := hp.2.1
    unfold imageRestAt at hI
    obtain ⟨hci, ⟨t, ht⟩, -⟩ := hI
    have hm : metaIs D (j, t) := ⟨hci, ht⟩
    isplitr
    · ipureintro
      rw [metaTermOf_of_metaIs hm]
      exact hm
    icases Hp with (%h | #h)
    · ileft; ipureintro; exact h
    · iright; imodintro; iexact h
  · simp only [srvImageM]
    unfold srvImageOn dbImageOn
    iintro ⟨⟨%γk, -, %A, %u, -, %hp, -⟩, #Hp⟩
    have hI := hp.2.1
    unfold imageRestAtOn at hI
    obtain ⟨hci, ⟨t, ht⟩, -⟩ := hI
    have hm : metaIs D (j, t) := ⟨hci, ht⟩
    isplitr
    · ipureintro
      rw [metaTermOf_of_metaIs hm]
      exact hm
    icases Hp with (%h | #h)
    · ileft; ipureintro; exact h
    · iright; imodintro; iexact h

/-- **The revival's take from the crash contract's snapshot directory** (`bootstrapBackend.specRestartAt`'s take, at
the token `snapSaved γd`): the directory's bare handle (F1 option 2) at the member's images and removal counter `γm`, and the counter's
authority at `c ≤ k + 1`, give, for a saved index `j` above `k` (and `b`), the `.snap.db` of index `j` held (the counter
raised to `j + 1` sealed in it), its meta keys at `j` and its stored pair committed. -/
theorem srvSnapTake (sd : GoString) (γ : SrvRaft) (γd γm : GName) (c : Nat) (k b : w64)
    (hc : c ≤ uint.nat k + 1) :
    ⊢ snapDirInvB sd γd (srvImageM (GF := GF) γ.authOn γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) -∗
      monoNatAuthOwn γm 1 c -∗
      ∀ j : w64, ⌜uint.Z k < uint.Z j ∧ uint.Z b < uint.Z j⌝ -∗ snapSaved γd j -∗ £ 1 -∗
        |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF), storage.snapHeld (snap.snapDBPath sd j) Dj Rj ∗
          ⌜metaIs Dj (j, metaTermOf Dj)⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair γ.cl j (metaTermOf Dj)) := by
  iintro #Hsd Hγm %j %hj Hsv Hlc Hnc
  have hcp : c ≤ uint.nat j := by
    have h1 := hj.1
    word
  ihave Htake := snapRmM_take (GF := GF) γm j c hcp
  icases Htake with ⟨Hno, Hup⟩
  iunfold snapRmM at Hno
  iunfold snapRmM at Hup
  imod snapDir_take sd γd (srvImageM γ.authOn γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) j
      (monoNatAuthOwn γm 1 c) (monoNatAuthOwn γm 1 (uint.nat j + 1))
      $$ Hlc Hsd Hsv Hγm Hno Hup Hnc with ⟨Hnc, %Dj, Hheld, #HimgJ⟩
  ihave ⟨%hmJ, #HprJ⟩ := srvImageM_meta γ.authOn γ j Dj $$ HimgJ
  imodintro
  iframe Hnc
  iexists Dj, iprop(monoNatAuthOwn γm 1 (uint.nat j + 1))
  iframe Hheld
  isplitr
  · ipureintro; exact hmJ
  iexact HprJ

end defs

end EtcdGrove
end Perennial
