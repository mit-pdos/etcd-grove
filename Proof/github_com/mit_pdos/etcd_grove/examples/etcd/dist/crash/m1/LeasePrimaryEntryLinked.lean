/- The lease-primary commit observes the installed hook's saved index.
The member's ticket turns the sync at that index into a durable bound for
the same generation before the lessor can promote. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeasePrimaryForce
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NormalPrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyLeaseSnap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPairLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryCall
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapSendBranch

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver etcd_dist.Skel
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [pkg : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

open go_etcd_io.raft.v3
/-- Each generation of this member can publish a durable lower bound
when its installed transaction commits. -/
def PrimaryLaw (M : SrvLent GF) : Prop :=
  ∃ reg, M.rowOk = spenderRowOk reg ∧ M.leaseWal = true ∧
    ∀ (T : Cluster → TMFam GF) (Th : Cluster → ApplyNames → TMFam GF)
      (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster) (ai : w64) (Rest : IProp GF),
      let R := srvSnapResL (some M) s E γA cl ai (T cl) (Th cl)
      M.Hn ⊢ srvKVSyncedAt E ai -∗ (Rest ∗ R) -∗ |NC={⊤}=> (Rest ∗ R) ∗
        ∃ cap : GName, floorMem reg cap ∗ monoNatLbOwn cap (uint.nat ai)

theorem normalPrimary_live
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF) (qo : Option Qp)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    [∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (T : Cluster → TMFam GF) (Th : Cluster → ApplyNames → TMFam GF)
    (hFz : ∀ cl, tmFreezeDLawH (GF := GF) (hG := hG) cl (T cl) (CIPc cl) (Th cl))
    (M : SrvLent GF) (hmono : SrvLent.monoOpt (some M)) (γn : RNNames GF) (q : Qp)
    (hpri : PrimaryLaw M) :
    NormalPrimaryOps (applySnapTicket true (some M) hmono T Th γn q) links prs qo CIPc HkS T Th := by
  obtain ⟨reg, hrow, hw, hraise⟩ := hpri
  intro s γ ci TM E ρ r k0 A m rq member Rest hrev ht hd hdec hk hmem hi hv hnw
  iintro ⟨#Hpkg, #Hsrv, #Hki, #Hri, #Hlog, Hlc⟩
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨%hr, #Hsci, -, ⟨%fv, #Hfv⟩, -⟩
  iunfold isServerCI at Hsci
  icases Hsci with ⟨-, #Hci, #Hinv, -⟩
  iunfold srvFieldsAtM at Hfv
  icases Hfv with ⟨-, -, -, -, -, %he, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hbh, -⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfix⟩ := he
  have heq : E.lpForce = srvLPForce s r.kv (mvcc.api.mvccLeases E.γ) E.lpRow := by
    rw [hfix.force, ← hr]
  ihave #Htp := srvRaftLogInv_termPos srvTermPos_of_cluster_holds r.raft $$ Hri
  imod kv_claimPfx_on r.raft r.kv A m rq hdec hk ht hd hnw $$ Hki Hri Hlog with ⟨%Pc, #Hpc, %hp⟩
  obtain ⟨hlast, hcl, -, hequiv⟩ := hp
  obtain ⟨j, hj⟩ := hcl member hmem
  have hc := kvClaim_snoc_LP r.kv A m rq ht hd hv hdec hk
  ihave Hent : iprop(|={⊤}=> □ (⌜member ≠ W64 0⌝ -∗ enteredByCluster r.raft.raft.cl member)) $$ []
  · by_cases hn : member = W64 0
    · imodintro; iintro !> %h; exact False.elim (h hn)
    imod kv_primary_entered r.raft r.kv (A ++ [m]) m rq member (by simp) hdec hk ht hd hmem hn
      $$ Hki Hri Hlog with #He
    imodintro; iintro !> -; iexact He
  imod Hent with #Hent
  imodintro
  iintro %B Htie
  ihave ⟨Htie,Ht⟩ : iprop(E.BkTie B ∗ E.BkTie B) $$ [Htie]
  · iunfold srvBeHooked at Hbh
    icases Hbh with ⟨%D, %bh, %lg, %gx, %hh, -⟩
    rw [hh.1]; icases Htie with #Ht
    isplitl []; · iexact Ht
    iexact Ht
  iframe Htie
  rw [heq]
  cases hopt : E.lpRow with
  | none =>
    iunfold srvLPForce
    itrivial
  | some row =>
    iunfold srvLPForce
    iintro #Hmid
    iunfold primaryForce
    iintro ⟨⟨Hstate, HR⟩, Hticket⟩
    let tk := applySnapTicket true (some M) hmono T Th γn q
    ihave ⟨Hticket, %hrow', %hnode, #Hwal⟩ :
        iprop(primaryTicket tk s γ E r m.index ∗ ⌜M.rowOk E.lpRow r⌝ ∗ ⌜γn.node = r.raft.raft⌝ ∗
          srvLeaseWal (some M) γn s) $$ [Hticket]
    · simp only [tk, primaryTicket, applySnapTicket, ↓reduceIte, SrvLent.rowAt]
      icases Hticket with ⟨HS, %hro, %hno, #HW, HT⟩
      ihave #Hw := HW $$ %hrev
      iframe HS HT HW Hw; ipureintro; exact ⟨⟨hro, hno⟩, hro hrev, hno⟩
    rw [hrow, spenderRowOk, hopt, ite_eq_left hrev] at hrow'
    obtain ⟨hz, hrow'⟩ := hrow'
    have hrow'' := Option.some.inj hrow'
    subst row
    iunfold srvLeaseWal at Hwal
    simp only [hw, ↓reduceIte]
    icases Hwal with ⟨#Hid, %hn, #Hwal⟩
    icombine Hmid Hid gives %hmid
    have hmid' : member = γn.id := hmid
    subst member
    ihave #Hentered := Hent $$ %hn
    have hnz : m.index ≠ W64 0 := by intro h; rw [h] at hv; word
    have hai : uint.nat m.index = (A ++ [m]).length := by
      rw [hz] at hi
      simp at hi
      simp; word
    let st : ApplyState := ⟨m.index, m.index, m.index, false⟩
    let R := primaryTicket tk s γ E r m.index
    ihave Hraise : iprop(srvKVSyncedAt E m.index -∗ R -∗ |NC={⊤}=> R ∗
        ∃ cap : GName, floorMem reg cap ∗ monoNatLbOwn cap (uint.nat m.index)) $$ [Hlc]
    · iintro #Hsync HT Hnc
      simp only [R, tk, primaryTicket, applySnapTicket, ↓reduceIte, SrvLent.ownOpt, SrvLent.cbOpt, SrvLent.hnOpt]
      icases HT with ⟨HS, %hro, %hno, #Hw, HT⟩
      imod Hwal $$ %q [HT Hlc] Hnc with ⟨Hnc, HT, Hnz⟩
      · iframe HT Hlc; rw [hnode]; iexact Hentered
      imod hraise T Th s E γ r.raft.raft.cl m.index iprop(True) $$ Hnz Hsync [HS] Hnc with ⟨Hnc, ⟨-, HS⟩, Hcap⟩
      · iframe HS
      imodintro; iframe Hnc Hcap HS HT Hw; ipureintro; exact ⟨hro, hno⟩
    ihave Ha := primaryForce_live hOn hSave hPut hUR hID hName hSafe r.raft r.kv reg γn.id
      (kvClaim r.kv A + W64 1) j (mvcc.api.mvccLeases E.γ) (A ++ [m]) Pc hrev hj hlast.1 hequiv
      (congrArg uint.nat hc) s γ ci E B (T r.raft.raft.cl) (Th r.raft.raft.cl) (CIPc r.raft.raft.cl)
      (hFz _) (prs r k0 γ.ph.ls) (links r k0 ρ.lw) qo st rfl hai hnz Rest R
      $$ [$Hpkg $Hbh $Ht $Hci $Htp $Hinv $Hki $Hpc $Hlog $Hraise]
    iunfold primaryForce at Ha
    ihave Hact := Ha $$ [Hstate HR Hticket]
    · iframe HR Hticket; iExactEq Hstate; rfl
    iExactEq Hact; rfl

end Perennial.EtcdGrove
