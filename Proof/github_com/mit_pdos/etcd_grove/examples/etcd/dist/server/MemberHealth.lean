/-
**What a started member's health endpoints read of it** (#102 item 9, 2026-12-22): `etcdhttp.healthReadSrv` from the
member `memberUpAt`, in both auth modes and before it is ready (etcd serves its health endpoints while it waits). No
trusted text: a proved lemma. Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRunB
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthRead

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [http_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- **The member installs its health endpoints**: its server's facts are the health checks', with the pools their
requests borrow from (`srvReqPools`, of a member that never stops unless `stop`). `fl`: whether its address's protocol
has a `503` of a serializable check. -/
theorem memberUpAt_healthRead (au : Bool) (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc)
    (γn : NetNames GF) (id : w64) (m : lease.Mode) (γl : GName) (ready : Bool) (high : List EntryModel)
    (Ready : apply.AEnv GF → IProp GF) (df : Option (Loc → apply.AEnv GF → IProp GF)) (pub wt : Bool) (fl : Bool)
    (hfl : au = true → fl = true) {stop : Bool} :
    memberUpAt (GF := GF) au K s ρ E₀ lg γn id m γl ready high Ready df pub wt stop ⊢
      (memberUpAt au K s ρ E₀ lg γn id m γl ready high Ready df pub wt stop ∗
      ∃ (E : apply.AEnv GF) (γw : GName), ⌜envAgree E E₀ ∧ ρ.kv.au = au⌝ ∗
        etcdhttp.healthReadSrv s E { ρ with wait := γw } ρ.rd fl ∗ srvRevokeBuilt s E ∗ srvReqPools s E ρ.rd (!stop)) := by
  cases df
  all_goals
    iintro H
    iunfold memberUpAt at H
    icases H with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hrs, #Hcvo, #Hreq, #Hrd, Hauth, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc,
      #Hlrd, Hright, Hcca⟩
    ihave ⟨Hauth, #Hlb, #Hroot⟩ : iprop((bif au then iprop(srvAuthLb s E ∗ srvAuthStoreOn s E.authMode E.RD ∗
          memberRegistry E ρ.rd.raft ∗ srvRootAuthAt s E.authMode ∗
          (bif ready then Ready E else srvReadyRecvAt s (readyPublished E ρ high))) else
        bif pub then iprop(srvAuthLb s E ∗ (bif ready then Ready E else srvReadyRecvAt s (readyPublished E ρ high)))
          else srvAuthLb s E) ∗
        srvAuthLb s E ∗ □ (⌜ρ.kv.au = true⌝ → srvRootAuthAt s E.authMode)) $$ [Hauth]
    · cases au
      · simp only [Bool.cond_false]
        ihave ⟨Hauth, #Hlb⟩ : iprop((bif pub then
            iprop(srvAuthLb s E ∗ (bif ready then Ready E else srvReadyRecvAt s (readyPublished E ρ high)))
            else srvAuthLb s E) ∗
            srvAuthLb s E) $$ [Hauth]
        · cases pub <;> simp only [Bool.cond_false, Bool.cond_true]
          · icases Hauth with #Hlb
            iframe Hlb
          · icases Hauth with ⟨#Hlb, Hr⟩
            iframe Hlb Hr
        iframe Hauth Hlb
        iintro !> %h
        rw [HE.2.1] at h; cases h
      · simp only [Bool.cond_true]
        icases Hauth with ⟨#Hlb, #Hstore, #Hreg, #Hroot, Hr⟩
        iframe Hlb Hstore Hreg Hr
        isplitr
        · iexact Hroot
        iintro !> -; iexact Hroot
    first
      | icases Hcca with ⟨HD, #Hcf⟩
      | icases Hcca with #Hcf
    isplitr []
    · iunfold memberUpAt
      try dsimp only
      iexists E, cfg, γw
      isplitr
      · ipureintro; exact HE
      iframe Hpool Hrs Hcvo Hreq Hrd Hauth Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hright
      first
        | iframe HD Hcf
        | iframe Hcf
    iexists E, γw
    isplitr
    · ipureintro; exact ⟨HE.1, HE.2.1⟩
    iframe Hrs Hpool
    iapply etcdhttp.healthReadSrv_of_member s E { ρ with wait := γw } ρ.rd fl (fun h => hfl (HE.2.1.symm.trans h))
    iframe Hreq Hrd Hlb Hrs Hcf Hroot

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
