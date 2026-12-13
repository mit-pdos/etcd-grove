/- I-L, I-B, I-F. The update at the registered backend's actual commit. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentJoin

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

open Classical in
/-- I-L, I-B, I-F. Commit at the live writer's registration. The backend
cap advances with the fallback data. The lock generation's private floor
advances with the current data. The stage share stays inside the update. -/
theorem obsInX_liveCommit (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (nm : SrvLate)
    (bk : mvcc.KBReal) (γ : ApplyNames) (π : ApplyPhys) (Ir : IProp GF) (Q : w64 → IProp GF)
    (S : Data) (X : VData) (q qc : Qp) (k0 : Nat) (s : ApplyState) (B : List EntryModel)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path) (hP : ciKeys bk.P)
    (hbase : γr.raft = lateRN γr.raft.raft nm) (hkv : nm.γk = γr.kv)
    (hpd : s.pending = false) (hok : commitOk s (metaIdx S))
    (hrest : B = [] → restImgI γr k0 B S) (hi : uint.nat (metaIdx S) = B.length)
    (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (c : DataNU) (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (γc γb : GName) (r : Option Nat) (Dl Dn D : Data) (hd : metaIdx D = π.m0.1) (ht : metaRaftTermOf D = π.rk0) :
    let Pk := batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P Ir Q)
    let R := iprop(mvccBackend γm q (etcdStorage bk) Pk ∗ ixLinkAt γr.raft.raft nm s ∗
      ghostVar nm.γs.cr qc (crevOf γr.kv B) ∗
      dghostVar π.ck (DFrac.own (1 : Qp).half) (kvClaim γr.kv B))
    let O := obsInX bk.γB bk.P (mvccW bk.gx) Pk S X
    srvRaftLogInv γr.raft -∗ stageHk γb γr k0 (uint.nat π.m0.1) bk.P S -∗
    dsRt γr.raft.raft.cl none D -∗
    (∀ rt : w64, ⌜rt ≠ W64 0 ∧ metaRaftTermOf S = some (metaIdx S, rt)⌝ -∗
      srvRtCert γr.raft.raft.cl (metaIdx S) rt) -∗
    kvStoreInv kv γm γr on nm.γs -∗ srvRLogLb γr.raft B -∗
    kbStageB c γc γb r Dl Dn -∗ srvFloorLast π.q Dn -∗ O -∗ R ={(⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN}=∗
    kbStageB c γc γb r (if S = Dn then Dl else Dn) S ∗ srvFloorLast π.q S ∗ O ∗ R := by
  intro Pk R O
  iintro #HL #Hstage #HD Htag Hi #HB HK Hlast Ho HR
  icases obsInX_floorLast γr.raft.raft.cl γ π bk.γB bk.P hP (mvccW bk.gx) Ir Q Dn S X $$ [Ho Hlast] with
      ⟨⟨%hle, #Hnew⟩, Ho, -⟩
  · iframe Ho Hlast
  imod kbStageB_step_obs c γc γb r Dl Dn S _ iprop(O ∗ R) hle $$ HK [Ho HR] [Hi Htag]
    with ⟨HK, Ho, HR⟩
  · iframe Ho HR
  · iintro %n Ha ⟨Ho, HR⟩
    imod obsInX_liveSaved Hp Hr Hc kv γm γr on nm bk γ π Ir Q S X q qc k0 s B path hns hP
      hbase hkv hpd hok hrest hi hp hpin.1 γb n D hd ht
      $$ HL Hstage HD Htag Hi HB Ha Ho HR with ⟨Ha, Ho, HR, Hsv⟩
    icases hkSaved_project c.γ γr k0 _ n bk.P S hp hc hpin $$ [$HL $Hsv] with ⟨Himg, Hconf, Hrt, %hpre⟩
    imodintro
    iframe Ha Ho HR
    iunfold dbCertP
    iframe Himg Hconf Hrt
    ipureintro; exact hpre
  imodintro
  iframe HK Hnew Ho HR

end Perennial.EtcdGrove.etcd_dist.Skel
