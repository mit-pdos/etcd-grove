/- I-L. The registered writer across entries skipped by the server. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentGeneration
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. Both skip_done_srv call sites supply one of these two facts.
The KV identity alone would say nothing about compaction or claims. -/
theorem writer_skip_values (k : KVNames) (A T : List EntryModel)
    (ht : ∀ e ∈ T, e.data = [] ∨ e.typ ≠ W32 0) :
    kvModel k (A ++ T) = kvModel k A ∧ crevOf k (A ++ T) = crevOf k A ∧
      kvClaim k (A ++ T) = kvClaim k A := by
  induction T generalizing A with
  | nil => simp
  | cons e T ih =>
    have he := ht e (by simp)
    have hw : kvModel k (A ++ [e]) = kvModel k A :=
      kvModel_snoc_nonwrite k A e (he.imp_right Or.inl)
    have hc : crevOf k (A ++ [e]) = crevOf k A := by
      rw [crevOf_snoc]
      rcases he with hd | hn
      · simp [kvCrevEntry, hd]
      · rw [kvCrevEntry, ite_eq_right hn]
    have hq : kvClaim k (A ++ [e]) = kvClaim k A := by
      rw [kvClaim_snoc]
      rcases he with hd | hn
      · simp [claimStep, hd]
      · rw [claimStep, ite_eq_right (fun h => hn h.1)]
    obtain ⟨hl, hr, hp⟩ := ih (A ++ [e]) (fun m h => ht m (List.mem_cons_of_mem _ h))
    rw [show A ++ e :: T = (A ++ [e]) ++ T by simp]
    exact ⟨hl.trans hw, hr.trans hc, hp.trans hq⟩

/-- I-L. Change only the prefix witnessing the registration. Log
agreement fixes the hidden prefix at i. All four fractions, the
registration predicate and the pending changes are reused verbatim. -/
theorem writer_reindex (γr : ReadNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (i j : w64) (A B : List EntryModel) (hi : uint.nat i = A.length) (hj : uint.nat j = B.length)
    (hl : kvModel γr.kv A = kvModel γr.kv B) (hc : crevOf γr.kv A = crevOf γr.kv B)
    (hq : kvClaim γr.kv A = kvClaim γr.kv B) :
    srvRLogLb γr.raft A ∗ srvRLogLb γr.raft B ∗ heldWriter (GF := GF) γr π bk i ⊢
      heldWriter γr π bk j := by
  iintro ⟨#HA, #HB, Hw⟩
  iunfold heldWriter at Hw
  icases Hw with ⟨%kv, %γm, %on, %γs, %Reg, %q, %ql, %qc, %qa, %C, %pd, #Hi, #HC, %hn, Hbe, Hs, Hr, Hq⟩
  ihave %he := srvRLogLb_eq_of_len γr C A (hn.symm.trans hi) $$ [$HC $HA]
  subst C
  rw [hl, hc, hq]
  iunfold heldWriter
  iexists kv, γm, on, γs, Reg, q, ql, qc, qa, B, pd
  iframe Hi HB Hbe Hs Hr Hq
  ipureintro; exact hj

open Classical in
/-- I-L, I-F. Use a registration on either side of a skipped interval
with the actual generation hook. The caller supplies the committed
history and the skipped entries, not model equalities. Return the
ordinary lock and the registration at its original index. -/
theorem writer_commit_skipped (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (c : DataNU) (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (γc γb δ : GName) (r : Option Nat) (Pr : GMap GoString BktData → IProp GF)
    (Dl Dn S : Data) (X : VData) (i : w64) (A B T : List EntryModel)
    (hi : uint.nat i = A.length) (hm : uint.nat (metaIdx S) = B.length)
    (hgap : A = B ++ T ∨ B = A ++ T) (ht : ∀ e ∈ T, e.data = [] ∨ e.typ ≠ W32 0) :
    let I := iprop(Ir ∗ gatePin δ bk.γB γb)
    let Pk := batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P I Q)
    let O := obsInX bk.γB bk.P (mvccW bk.gx) Pk S X
    let R := heldWriter γr π bk;
    ⊢ srvRaftLogInv γr.raft -∗ srvRLogLb γr.raft A -∗ srvRLogLb γr.raft B -∗
      kbStageB c γc γb r Dl Dn -∗ srvFloorLast π.q Dn -∗ O -∗ Pr (rbData bk.P S) -∗ R i -∗
      □ generationHk δ bk.γB γr k0 (uint.nat π.m0.1) bk.P S
      ={(⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN}=∗
      kbStageB c γc γb r (if S = Dn then Dl else Dn) S ∗ srvFloorLast π.q S ∗
      O ∗ Pr (rbData bk.P S) ∗ R i := by
  intro I Pk O R
  have h : kvModel γr.kv A = kvModel γr.kv B ∧ crevOf γr.kv A = crevOf γr.kv B ∧
      kvClaim γr.kv A = kvClaim γr.kv B := by
    rcases hgap with rfl | rfl
    · exact writer_skip_values γr.kv B T ht
    · obtain ⟨hl, hr, hq⟩ := writer_skip_values γr.kv A T ht
      exact ⟨hl.symm, hr.symm, hq.symm⟩
  iintro #HL #HA #HB HK Hlast Ho HPr Hw #Hhk
  ihave #Hlaw := cmtLastLawR_generation Hp Hr Hc γr k0 γ π bk Ir Q path hns hP hp c hc hpin
    γc γb δ r Pr $$ HL
  iunfold cmtLastLawR at Hlaw
  ihave Hw := writer_reindex γr π bk i (metaIdx S) A B hi hm h.1 h.2.1 h.2.2 $$ [$HA $HB $Hw]
  have he := obsInX_held γr.raft.raft.cl γ π bk hP I Q R S X
  ihave Ho := he.2 $$ [$Ho $Hw]
  imod Hlaw $$ %Dl %Dn %S %X HK Hlast Ho HPr [] with ⟨HK, Hnew, Ho, HPr⟩
  · iintro !>; iexact Hhk
  icases he.1 $$ Ho with ⟨Ho, Hw⟩
  imodintro
  iframe HK Hnew Ho HPr
  iapply writer_reindex γr π bk (metaIdx S) i B A hm hi h.1.symm h.2.1.symm h.2.2.symm $$ [$HB $HA $Hw]

end Perennial.EtcdGrove.etcd_dist.Skel
