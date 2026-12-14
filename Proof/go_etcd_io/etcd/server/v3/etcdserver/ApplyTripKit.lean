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

/-- I-L. (layer C) **`applyAll`'s triple kit**: a bound `B0` above an unloaded non-zero boot index, and, for raft's
term `rt` of a batch through `n` (`rnRtOk`), the supply at the mirror after the batch up to `max n B0`. -/
def ciTripKit (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (γ : ApplyNames) (st : ApplyState)
    (γn : RNNames GF) (rtm : w64) : IProp GF :=
  iprop(∃ B0 : Int, ⌜st.k = W64 0 → γ.m0.1 ≠ W64 0 → uint.Z γ.m0.1 ≤ B0⌝ ∗
    □ ∀ (rt : w64) (n : Nat), rnRtOk γn rt n -∗ ⌜rtMax rtm rt ≠ W64 0⌝ -∗
      ciTripUpTo Trip cl (rtMax rtm rt) (max (n : Int) B0))

instance ciTripKit_persistent (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (γ : ApplyNames)
    (st : ApplyState) (γn : RNNames GF) (rtm : w64) : Persistent (ciTripKit (GF := GF) Trip cl γ st γn rtm) := by
  unfold ciTripKit; infer_instance

/-- I-L. The default kit (`srvCITriple0`, from the nonzero mirror; `B0 := 2^64`). -/
theorem ciTripKit_zero (cl : Cluster) (γ : ApplyNames) (st : ApplyState) (γn : RNNames GF) (rtm : w64) :
    ⊢ ciTripKit (GF := GF) (srvCITriple0 cl) cl γ st γn rtm := by
  iunfold ciTripKit
  iexists (2 ^ 64 : Int)
  isplitr
  · ipureintro; intro _ _
    have : uint.Z γ.m0.1 < 2 ^ 64 := by word
    omega
  imodintro
  iintro %rt %n - %hnz
  iunfold ciTripUpTo
  imodintro
  iintro %i %_
  iapply (ciTripAt_zero cl (rtMax rtm rt) i hnz)

/-- I-L. (layer C) **The batch's supply from the kit** at `applyAll`'s call of `applyEntries`: the mirror after the
batch's `SetRaftTerm` (`rtm` when the batch is empty), the batch's indices at most `n`. -/
theorem ciTripKit_sup (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (γ : ApplyNames) (st : ApplyState)
    (γn : RNNames GF) (rtm rt : w64) (n : Nat) (ai f0 : w64) (ms A : List EntryModel)
    (hms : ms = [] ∨ (entriesFrom f0 ms ∧ uint.Z f0 ≤ uint.Z ai + 1)) (hai : uint.Z ai = A.length)
    (hn : (A ++ unapplied ai ms).length = n)
    (hrt : unapplied ai ms = [] ∨ (if ms.isEmpty then rtm else rtMax rtm rt) ≠ W64 0) :
    ciTripKit (GF := GF) Trip cl γ st γn rtm ∗ rnRtOk γn rt n ⊢
      ciTripSup Trip cl (if ms.isEmpty then rtm else rtMax rtm rt) γ st (unapplied ai ms) := by
  iintro ⟨#Hk, #Hr⟩
  by_cases he : unapplied ai ms = []
  · rw [he]; iapply (ciTripSup_nil _ _ _ _ _)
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
  icases Hk with ⟨%B0, %hB0, #Hu⟩
  ihave #Hup := Hu $$ %rt %n Hr %hnz
  iunfold ciTripSup
  iexists (max (n : Int) B0)
  iframe Hup
  ipureintro
  exact ⟨fun m hm => by have := hidx m hm; omega,
    fun _ hk hm0 => by have := hB0 hk hm0; omega⟩

end kit

end EtcdGrove
end Perennial
