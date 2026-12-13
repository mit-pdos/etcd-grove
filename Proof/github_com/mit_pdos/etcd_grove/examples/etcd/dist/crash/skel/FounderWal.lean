/- Lean-first. G10 W74. Project an actual state record from the
   surviving WAL using a certificate at the same Raft member. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RaftProto
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.WalLastReadEq
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.SavedCommit
public import Proof.go_etcd_io.raft.v3.FounderLeader

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 WalFs WalEnc
variable [GooseExts]

/-- I-W. Snapshot and drop records never change the last saved hard
state. A Save of entries with an empty hard state does not change it either. -/
theorem no_record_last {H : WalHist} (h : ¬ walHasState H) :
    walLastHS H = hsZero := by
  unfold walLastHS
  induction H with
  | nil => rfl
  | cons op H ih =>
    have hn : ¬ walHasState H := by
      rintro ⟨s, es, hm, he⟩
      exact h ⟨s, es, List.mem_cons_of_mem _ hm, he⟩
    rw [List.foldl_cons]
    cases op with
    | save s es =>
      have he : hsEmptyP s := Classical.byContradiction fun ne =>
        h ⟨s, es, List.mem_cons_self .., ne⟩
      simp only [phsNext_empty hsZero s he]
      exact ih hn
    | snap _ _ => exact ih hn
    | drop _ => exact ih hn

theorem record_of_term {H : WalHist}
    (hp : 0 < uint.Z ((walRead H).getD walFresh).hs.Term') : walHasState H := by
  cases he : walRead H with
  | none =>
    rw [he] at hp
    exact absurd hp (show ¬ (0 : Int) < 0 from Int.lt_irrefl _)
  | some σ =>
    have hh : σ.hs = walLastHS H := walReadCut_hs (k := 0) (by simpa [walReadCut] using he)
    rw [he] at hp
    change 0 < uint.Z σ.hs.Term' at hp
    apply Classical.byContradiction
    intro hn
    rw [hh, no_record_last hn] at hp
    exact absurd hp (show ¬ (0 : Int) < 0 from Int.lt_irrefl _)

section disk
variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- I-W. At an arbitrary surviving cut the leader's early_bound evidence
rules out both an absent WAL and a read without a state record. -/
theorem founder_read_term (cl : Cluster) (id : w64) (w : Robust.WalAbs) :
    ⊢ (□ ∀ S, raftState (GF := GF) cl id S -∗ raftState cl id S ∗ ⌜0 < uint.Z S.term⌝) -∗
      raftProtoX cl id w -∗ raftProtoX cl id w ∗ ⌜0 < uint.Z (walLastRead w).hs.Term'⌝ := by
  unfold raftProtoX walLastRead
  iintro #Hcert
  cases he : w.contents? with
  | none =>
    iintro ⟨HS, -⟩
    icases Hcert $$ %RaftState.init HS with ⟨-, %hp⟩
    exact absurd hp (show ¬ (0 : Int) < 0 from Int.lt_irrefl _)
  | some σ =>
    unfold raftDurAt Perennial.EtcdGrove.wal.crashImageR
    iintro ⟨%S, HS, Hv, %hf, Hrest⟩
    icases Hcert $$ %S HS with ⟨HS, %hp⟩
    isplitl
    · iexists S
      iframe HS Hv Hrest
      ipureintro; exact hf
    · ipureintro
      change 0 < uint.Z σ.hs.Term'
      rw [hf.1.2.2.2.1]
      exact hp

/-- I-W. Preserve the crash resources, exposing the missing premise of
walReadAllOk_savesBoot at the actual surviving history. -/
theorem founder_has_state (cl : Cluster) (id : w64) (md : Robust.WalMeta) (H : WalHist) (m : Nat) :
    ⊢ (□ ∀ S, raftState (GF := GF) cl id S -∗ raftState cl id S ∗ ⌜0 < uint.Z S.term⌝) -∗
      raftProtoX cl id (Robust.walAbsOfHist md H m) -∗
      raftProtoX cl id (Robust.walAbsOfHist md H m) ∗ ⌜walHasState H⌝ := by
  iintro #Hcert HX
  icases founder_read_term cl id _ $$ Hcert HX with ⟨HX, %hp⟩
  iframe HX
  ipureintro
  rw [walLastRead_ofHist] at hp
  exact record_of_term hp

/-- I-W. Keep the separate writer invariant explicit. This read prior
to catch-up cannot lower the commit below a bound on every saved state. -/
theorem founder_read_commit (cl : Cluster) (id : w64) (md : Robust.WalMeta)
    (H : WalHist) (m b cut : Nat) (s : w64 × w64) (σ : StorContents)
    (hr : walReadAllOk H cut s σ) (hb : walSavesBoot b H) :
    ⊢ (□ ∀ S, raftState (GF := GF) cl id S -∗ raftState cl id S ∗ ⌜0 < uint.Z S.term⌝) -∗
      raftProtoX cl id (Robust.walAbsOfHist md H m) -∗
      raftProtoX cl id (Robust.walAbsOfHist md H m) ∗ ⌜b ≤ σ.commit⌝ := by
  iintro #Hcert HX
  icases founder_has_state cl id md H m $$ Hcert HX with ⟨HX, %hh⟩
  iframe HX
  ipureintro; exact walReadAllOk_savesBoot hr hb hh

end disk
end Perennial.EtcdGrove.etcd_dist.Skel
