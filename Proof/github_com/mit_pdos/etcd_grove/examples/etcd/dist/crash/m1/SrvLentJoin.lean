/- Lean-first. I-L, I-F and I-B. The saved hook observation at a live
registered store, and installation of the ordering law at the actual open. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentKey
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentMeta
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentFloor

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

/-- I-L, I-F and I-B. At a live commit the current store, its apply link
and its two mirrors give the strict key row. The rest view gives membership.
An unchanged tag uses the opened certificate, a new tag uses its save proof.
All four linear store resources go back to the caller at the commit mask. -/
theorem obsInX_liveSaved (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (nm : SrvLate)
    (bk : mvcc.KBReal) (γ : ApplyNames) (π : ApplyPhys) (Ir : IProp GF) (Q : w64 → IProp GF)
    (S : Data) (X : VData) (q qc : Qp) (k0 : Nat) (s : ApplyState) (B : List EntryModel)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path) (hP : ciKeys bk.P)
    (hbase : γr.raft = lateRN γr.raft.raft nm) (hkv : nm.γk = γr.kv)
    (hpd : s.pending = false) (hok : commitOk s (metaIdx S))
    (hrest : B = [] → restImgI γr k0 B S) (hi : uint.nat (metaIdx S) = B.length)
    (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true) (hc0 : γr.kv.c0 = W64 0)
    (γb : GName) (n : Nat) (D : Data) (hd : metaIdx D = π.m0.1) (ht : metaRaftTermOf D = π.rk0) :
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
    monoNatAuthOwn γb (1 : Qp).half n -∗ O -∗ R ={(⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN}=∗
    monoNatAuthOwn γb (1 : Qp).half n ∗ O ∗ R ∗ hkSaved γr k0 (uint.nat π.m0.1) n bk.P S := by
  intro Pk R O
  iintro #HL #Hstage #HD Htag Hi #HB Ha Ho HR
  ihave %hf := srvRaftLogInv_fresh γr.raft $$ HL
  have hz : γr.raft.ai0 = W64 0 := by rw [hf]
  ihave #Hk := Hstage
  iunfold stageHk at Hk
  icases Hk with ⟨#Hk, -⟩
  imod srvHk_conf γr k0 (uint.nat π.m0.1) bk.P S hp hc0 bk.γB path hns
    $$ [$HL $Hk] with ⟨%m, Hm, Hrow⟩
  icases obsInX_dsRt_cases γr.raft.raft.cl γ π bk.γB bk.P hP (mvccW bk.gx) Ir Q D S X none hd ht
    $$ [Ho] with ⟨Ho, Hrt⟩
  · iframe Ho HD
  ihave Hterm : iprop(dsRt γr.raft.raft.cl none S) $$ [Hrt Htag]
  · icases Hrt with (Hok | ⟨%rt, %h, Hget⟩)
    · iexact Hok
    iapply Hget
    iapply Htag $$ %rt
    ipureintro; exact h
  iapply obsInX_saved γr k0 γb n γ π bk.γB bk.P (mvccW bk.gx) Ir Q S X m R _
    $$ Hstage Ha Ho HR Hm Hrow Hterm [Hi]
  iintro - Ho ⟨Hbe, Hl, Hcr, Hck⟩
  imod obsInX_savedRows Hp Hr Hc kv γm γr on nm bk γ π Ir Q S X q qc k0 s B path hns hP
      hbase hkv hz hi hpd hok hrest $$ [Hi Hbe Hl Hcr Hck Ho] with ⟨Hbe, Hl, Hcr, Hck, Ho, Hs⟩
  · iframe Hi Hbe Hl Hcr Hck HB Ho
  imodintro
  iframe Ho Hs
  unfold R Pk
  iframe Hbe Hl Hcr Hck

/-- I-L, I-B and I-F. Recover the initial Last row from the lock that
bootstrapBackend has already allocated. The opener can discard the bound
at allocation. The payload stays independent of the chosen lock name. -/
theorem stageHk_seed (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl D : Data)
    (π : ApplyPhys) (hm : metaIs D π.m0) :
    kbStageB (GF := GF) c γf γb r Dl D ∗ srvLockQ π.q π.m0.1 ⊢
      kbStageB c γf γb r Dl D ∗ writeGate γb D ∗ srvLockQ π.q π.m0.1 ∗ srvFloorLast π.q D := by
  iintro ⟨HK, HQ⟩
  icases writeGate_open c γf γb r Dl D $$ HK with ⟨HK, #Hg⟩
  iframe HK Hg
  iapply srvFloor_open π.q D π.m0 hm $$ HQ

end Perennial.EtcdGrove.etcd_dist.Skel
