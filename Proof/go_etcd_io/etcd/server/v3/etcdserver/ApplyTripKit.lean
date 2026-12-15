/- Lean-first (no Rocq counterpart).
I-L. **`applyAll`'s triple kit** (#92 7696196499, option (b), layer C; ledger "The apply chain takes the CI, triple and
hook predicates", amendment B2): the batch's triple supply (`ciTripSup`, `HookAt.lean`) from raft's term for the batch
(`rnRtOk γn rt n`) at the mirror after the batch's `SetRaftTerm` (`rtMax rtm rt`), up to `max n B0`. The batch's indices
are at most `n` (`unapplied_index_le`: `applyAll`'s `uint.Z ai = |A|` and `|A ++ unapplied ai ms| = n`). The default kit
(`ciTripKit_zero`, `B0 := 2^64`) is `srvCITriple0`'s; the saved one (`SavedHookRun.lean`) the restart mirror's
(`rnMirrorA0`, `B0 := |γn.a0|`). Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HookAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftNode

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex

/-- I-L. (layer C) The batch's indices are at most the log's length after it (`applyAll`'s bound). -/
theorem unapplied_index_le [GooseExts] (ai f0 : w64) (ms A : List EntryModel) (n : Nat)
    (hf : entriesFrom f0 ms) (hle : uint.Z f0 ≤ uint.Z ai + 1) (hai : uint.Z ai = A.length)
    (hn : (A ++ unapplied ai ms).length = n) : ∀ m ∈ unapplied ai ms, uint.Z m.index ≤ n := by
  intro m hm
  have hu := unapplied_eq_drop ai ms (uint.Z f0) (fun j m h => (hf.2.2 j m h).1)
  rw [hu] at hm hn
  obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hm
  have hget : (ms.drop (uint.Z ai + 1 - uint.Z f0).toNat)[j]? = some m := by
    rw [List.getElem?_eq_getElem hj, hjm]
  rw [List.getElem?_drop] at hget
  have hidx := (hf.2.2 _ m hget).1
  simp only [List.length_append, List.length_drop] at hn hj
  omega

section kit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. (layer C) **`applyAll`'s triple kit**: for raft's term `rt` of a batch through `n` (`rnRtOk`), the supply
at the mirror after the batch up to `n` (C3: the boot pair's move is the raise kit's, `ciLoadSupC_batch`). -/
def ciTripKit (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (γn : RNNames GF) (rtm : w64) : IProp GF :=
  iprop(□ ∀ (rt : w64) (n : Nat), rnRtOk γn rt n -∗ ⌜rtMax rtm rt ≠ W64 0⌝ -∗
      ciTripUpTo Trip cl (rtMax rtm rt) (n : Int))

instance ciTripKit_persistent (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (γn : RNNames GF) (rtm : w64) :
    Persistent (ciTripKit (GF := GF) Trip cl γn rtm) := by
  unfold ciTripKit; infer_instance

/-- I-L. The default kit (`srvCITriple0`, from the nonzero mirror). -/
theorem ciTripKit_zero (cl : Cluster) (γn : RNNames GF) (rtm : w64) :
    ⊢ ciTripKit (GF := GF) (srvCITriple0 cl) cl γn rtm := by
  iunfold ciTripKit
  imodintro
  iintro %rt %n - %hnz
  iunfold ciTripUpTo
  imodintro
  iintro %i %_
  iapply (ciTripAt_zero cl (rtMax rtm rt) i hnz)

/-- I-L. (layer C) **The batch's supply from the kit** at `applyAll`'s call of `applyEntries`: the mirror after the
batch's `SetRaftTerm` (`rtm` when the batch is empty), the batch's indices at most `n`. -/
theorem ciTripKit_sup (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster)
    (γn : RNNames GF) (rtm rt : w64) (n : Nat) (ai f0 : w64) (ms A : List EntryModel)
    (hms : ms = [] ∨ (entriesFrom f0 ms ∧ uint.Z f0 ≤ uint.Z ai + 1)) (hai : uint.Z ai = A.length)
    (hn : (A ++ unapplied ai ms).length = n)
    (hrt : unapplied ai ms = [] ∨ (if ms.isEmpty then rtm else rtMax rtm rt) ≠ W64 0) :
    ciTripKit (GF := GF) Trip cl γn rtm ∗ rnRtOk γn rt n ⊢
      ciTripSup Trip cl (if ms.isEmpty then rtm else rtMax rtm rt) (unapplied ai ms) := by
  iintro ⟨#Hk, #Hr⟩
  by_cases he : unapplied ai ms = []
  · rw [he]; iapply (ciTripSup_nil _ _ _)
  have hmsne : ms ≠ [] := by intro h; subst h; exact he (by simp [unapplied])
  have hie : ms.isEmpty = false := by
    cases ms with
    | nil => exact absurd rfl hmsne
    | cons _ _ => rfl
  have hnz : rtMax rtm rt ≠ W64 0 := by
    rcases hrt with h | h
    · exact absurd h he
    · simp only [hie, Bool.false_eq_true, ↓reduceIte] at h; exact h
  obtain ⟨hf, hle⟩ := hms.resolve_left hmsne
  have hidx := unapplied_index_le ai f0 ms A n hf hle hai hn
  simp only [hie, Bool.false_eq_true, ↓reduceIte]
  iunfold ciTripKit at Hk
  ihave #Hup := Hk $$ %rt %n Hr %hnz
  iunfold ciTripSup
  iexists (n : Int)
  iframe Hup
  ipureintro
  exact fun m hm => hidx m hm

/-- I-L. (layer C) **The raise kit** (`applyAll`'s `SetRaftTerm`): the CI predicate survives the mirror's move
to `rtMax rtm r` for a batch term `r` committed through some `n` (`rnRtOk`). Persistent: the saved instance's from
the boot seal (`raise_saved`, `wp_ready_set`'s argument), the default's unconditionally (`ciRaiseKit_srv`). -/
def ciRaiseKit (P : w64 → w64 → w64 → IProp GF) (γn : RNNames GF) (rtm : w64) : IProp GF :=
  iprop(□ ∀ (r : w64) (n : Nat), rnRtOk γn r n -∗ □ (∀ (k t : w64), P k t rtm -∗ P k t (rtMax rtm r)))

instance ciRaiseKit_persistent (P : w64 → w64 → w64 → IProp GF) (γn : RNNames GF) (rtm : w64) :
    Persistent (ciRaiseKit (GF := GF) P γn rtm) := by
  unfold ciRaiseKit; infer_instance

/-- I-L. (layer C) **The load row after the batch's `SetRaftTerm`** (`applyAll`'s): the mirror `rtm` for an empty
batch, `rtMax rtm rt` otherwise; unloaded, the boot pair raised by the raise kit. -/
theorem ciLoadSupC_batch (CIP : w64 → w64 → w64 → IProp GF) (cl : Cluster) (γ : ApplyNames) (st : ApplyState)
    (γn : RNNames GF) (rtm rt : w64) (n : Nat) (ms : List EntryModel) :
    ciLoadSupC (GF := GF) CIP cl γ st rtm ∗ ciRaiseKit CIP γn rtm ∗ rnRtOk γn rt n ⊢
      ciLoadSupC CIP cl γ st (if ms.isEmpty then rtm else rtMax rtm rt) := by
  iintro ⟨#Hc, #Hk, #Hr⟩
  by_cases he : ms.isEmpty
  · simp only [he, ↓reduceIte]; iexact Hc
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  iunfold ciLoadSupC at Hc
  icases Hc with ⟨#Hld, #Hb⟩
  iunfold ciLoadSupC
  iframe Hld
  icases Hb with (%hl | #Hp)
  · ileft; ipureintro; exact hl
  iright
  iunfold ciRaiseKit at Hk
  ihave #Hup := Hk $$ %rt %n Hr
  imodintro
  iapply Hup; iexact Hp

/-- I-L. The default raise kit (`wp_ci_setRaftTerm`'s argument). -/
theorem ciRaiseKit_srv (cl : Cluster) (greg gdn : GName) (γn : RNNames GF) (rtm : w64) :
    ⊢ ciRaiseKit (GF := GF) (srvCIP cl greg gdn) γn rtm := by
  iunfold ciRaiseKit
  imodintro
  iintro %r %n - !> %k %t #Hp
  iunfold srvCIP at Hp
  icases Hp with ⟨#Hp, (%Hne | #Hbi)⟩
  · iunfold srvCIP
    iframe Hp
    ileft; ipureintro; exact rtMax_ne0 (Or.inl Hne)
  iunfold srvCIP
  iframe Hp
  iright; iexact Hbi

/-- I-L. (layer C) The run loop's default laws (`run_job_body`'s `hKit`/`hNext` at the mirror row `True`). -/
theorem runKit_default (cl : Cluster) (greg gdn : GName) (γn : RNNames GF) (rtm : w64) (n : Nat) :
    (iprop(True) : IProp GF) ⊢ ciTripKit (srvCITriple0 cl) cl γn rtm ∗ ciRaiseKit (srvCIP cl greg gdn) γn rtm := by
  iintro -
  isplitr
  · iapply ciTripKit_zero
  iapply ciRaiseKit_srv

theorem runNext_default (γn : RNNames GF) (old r : w64) (m n : Nat) :
    (iprop(True) : IProp GF) ∗ rnRtOk γn r n ⊢ iprop(True) := by
  iintro -; ipureintro; trivial

/-- I-L. (layer C) `s.consistIndex.SetRaftTerm(r)` at any CI predicate, through the raise kit. -/
theorem wp_ci_setRaftTermP (hR : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (ci : Loc) (P : w64 → w64 → w64 → IProp GF) (γn : RNNames GF) (rt r : w64) (n : Nat) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ ciRaftTerm γ.ci rt ∗ ciRaiseKit P γn rt ∗ rnRtOk γn r n) -∗
      ▷ (ciRaftTerm γ.ci (rtMax rt r) -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetRaftTerm"))
        (Val #r)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, Hrt, #Hk, #Hr⟩ HΦ
  iapply (hR ci γ.ci P rt r) $$ [Hrt] HΦ
  iframe Hpkg Hci Hrt
  iunfold ciRaiseKit at Hk
  iapply Hk $$ %r %n Hr

end kit

end EtcdGrove
end Perennial
