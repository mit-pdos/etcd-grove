/-
**A ready member can stop its server** (#102 item 6, 2026-12-24): `s.Stop()` (`EtcdServer.Stop`) from the ready member
`memberUpAt` that kept its stop right (`stop = true`) and the bootstrap evidence that `ReadyNotify` gave
(`readyForServe`), at any auth setting. What `server.MainLogger` does before it serves clients, at a member whose program
stops it. Not proved for a member that gave the right up for its health endpoints (`stop = false`): its server is never
stopped. Defs tier: `Stop`'s spec is a hypothesis. Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRunB
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StopKit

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

omit [HasExt netExt] package_sem client_sem in
/-- **The data directory's record out of what a lent start keeps for its stop** (`srvStop.dataDir`'s, at
`srvStop.keepL`): the configuration's two directory fields, where its WAL directory is its data directory's. -/
theorem keepL_dataDir (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (E : apply.AEnv GF)
    (γrn : RNNames GF) (γk : GName) (RD : IProp GF) (hw : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') :
    srvStop.keepL (GF := GF) s cfg E γrn γk RD ⊢ srvDataDir s cfg.DataDir' ∗ srvStop.keepL s cfg E γrn γk RD := by
  unfold srvStop.keepL
  iintro ⟨Hc, Hk, Hg, Hl, Ha, Hr, Hret, Hcp, Hreg, #Hdd, #Hwd, Hrest⟩
  isplitr
  · iunfold srvDataDir
    iframe Hdd
    rw [← hw]
    iexact Hwd
  iframe Hc Hk Hg Hl Ha Hr Hret Hcp Hreg Hrest
  iframe Hdd Hwd

/-- **The ready member stops its server** (see the file header). `hw`: the stop request is `srvStopReq`, without the
WAL's stop claim: a lent start (`wt = false`), or a start that keeps no crash side (`K = false`). The auth setting `au`
is any. The call itself is `stopKit_stop`. -/
theorem memberUpAt_stop (wp_Stop : EtcdServer.Stop.spec (GF := GF) (hG := hG)) (HLv : srvLevels (GF := GF))
    (au K wt : Bool) (hw : (wt && K) = false) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) (high : List EntryModel) (Ready : apply.AEnv GF → IProp GF)
    (df : Option (Loc → apply.AEnv GF → IProp GF)) (pub : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        memberUpAt au K s ρ E₀ lg γn id lm γl true high Ready df pub wt (stop := true) ∗ srvBootApplied ρ ∗ £ 1 }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Stop")) (Val #()))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hpkg, H, #Hboot, Hlc⟩ HΦ
  iunfold memberUpAt at H
  icases H with ⟨%E, %cfg, %γw, %HE, -, #Hrs, -, #Hreq, #Hrd, -, Hgo, Hlg, -, -, -, -, -, -, Hright, -⟩
  simp only [memberStopRow, Bool.cond_true, hw, srvStopReqK, Bool.cond_false]
  icases Hright with ⟨%γg, %dd, %w, #Hdd, Hright⟩
  iapply (stopKit_stop wp_Stop HLv s ρ) $$ [Hgo Hlg Hlc Hright]
  · iframe Hpkg Hboot Hlc
    iunfold stopKit
    ihave ⟨%Img, Hright⟩ : iprop(∃ Img : IProp GF, srvStopRightG s γg E ρ dd Img (srvStopReq s E ρ dd)) $$ [Hright]
    · cases K
      · simp only [Bool.cond_false]
        iexists srvStopImage ρ.rd.raft.raft ρ id dd
        rw [← srvStopRight_eq_G]
        iexact Hright
      · simp only [Bool.cond_true]
        iexact Hright
    iexists E, γw, γg, dd, Img
    iframe Hreq Hrd Hrs Hgo Hlg Hdd Hright
  iexact HΦ

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
