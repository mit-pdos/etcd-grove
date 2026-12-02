/-
The first ghost steps over `CSys` (the part `EpaxosStar/`'s own; as `Epaxos/`'s `GhostSimple.lean`): closing
the invariant after a step that keeps the streams, the kv state, the fired outputs and the ops
(`epInvB_close`), and `BeTheLeader` (`CStep.beLeader`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.GhostBasic

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model

attribute [local instance] GooseGlobalGS.gooseInvGS

theorem creachable_step {S S' : CSys} (h : CReachable S) (hs : CStep S S') : CReachable S' := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, CReach.step _ _ _ h hs⟩

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [EpCfg]

theorem netInvB_congr (γ : EpNames) {S S' : CSys} (hn : S'.core.net = S.core.net)
    (ho : S'.outbox = S.outbox) : netInvB (GF := GF) γ S' = netInvB γ S := by
  unfold netInvB netCellB netEntryB netOk; rw [hn, ho]

/-- The invariant closes on a reachable `S'` that keeps the streams, the outboxes, the kv state, the
fired outputs and the ops of `S`. -/
theorem epInvB_close (γ : EpNames) (S S' : CSys) (hR : CReachable S')
    (hn : S'.core.net = S.core.net) (hob : S'.outbox = S.outbox) (hkv : S'.kv = S.kv)
    (hf : S'.fired = S.fired) (ho : S'.ops = S.ops) :
    sysAuthB (GF := GF) γ S' -∗ kvHalf γ S.kv -∗
    (∃ F : GMap Nat KvO, firedAuth γ F ∗ ⌜∀ cid, F.lookup cid = S.fired cid⌝ ∗
      [∗map] cid ↦ o ∈ F, fired γ cid o) -∗
    netInvB γ S -∗
    ([∗list] o ∈ S.ops, connFresh o.2.cid true ∗
      ∃ (c : w64) (inp : KvI), clientConn γ o.2.cid c inp ∗ ⌜o.2.cmd = cmdOf inp⌝) -∗
    epInvB γ := by
  iintro Ha Hkv Hf Hn Ho
  iunfold epInvB
  iexists S'
  iframe Ha
  isplitr; · ipureintro; exact hR
  rw [hkv, hf, ho, netInvB_congr γ hn hob]
  iframe

theorem sysAuthB_rep (γ : EpNames) (S : CSys) (i : Nat) (σ : RS) (hi : i < nR) :
    sysAuthB (GF := GF) γ S -∗ repFragB γ i σ -∗ ⌜S.core.rs i = σ⌝ := by
  iintro Ha Hf
  ihave ⟨Hi, -⟩ := sysAuthB_acc γ S i hi $$ Ha
  iapply rep_agree γ S i σ $$ Hi Hf

/-- `BeTheLeader`: the model's `beLeader` step. -/
theorem ep_beTheLeaderB (γ : EpNames) (N : Namespace) (E : CoPset) (i : Nat) (σ : RS)
    (hE : ↑N ⊆ E) (hi : i < nR) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ repFragB γ i σ -∗ £ 1 ={E}=∗
      repFragB γ i { σ with isLeader := true } := by
  iintro #Hinv Hf Hlc
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := E \ ↑N) $$ Hlc Hi with Hi
  iunfold epInvB at Hi
  icases Hi with ⟨%S, Ha, %hR, Hkv, Hfired, Hn, Hops⟩
  ihave %hσ := sysAuthB_rep γ S i σ hi $$ Ha Hf
  subst hσ
  let S' : CSys :=
    { S with core := { S.core with rs := upd S.core.rs i { S.core.rs i with isLeader := true } } }
  have hR' : CReachable S' := creachable_step hR (CStep.beLeader S i hi)
  imod sys_updateB γ S S' i (S.core.rs i) (fun j hj => by simp [S', upd_other _ _ _ _ hj])
    (fun q => by simp [S']) ⟨rfl, rfl, rfl, fun _ => List.Subperm.refl _⟩ ⟨rfl, rfl⟩ $$ Ha Hf with ⟨Ha, Hf⟩
  imod Hclose $$ [Ha Hkv Hfired Hn Hops] with -
  · inext
    iapply epInvB_close γ S S' hR' rfl rfl rfl rfl rfl $$ Ha Hkv Hfired Hn Hops
  imodintro
  simp only [S', upd_same]
  iexact Hf

end ghost

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
