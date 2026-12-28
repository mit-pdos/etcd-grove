/-
**A member whose peers are served** (2026-12-25; Lean-first, no Rocq counterpart): the `V` of `embed.StartEtcd`'s laws for a deployment's member.

* `memberServedRow`: `memberStartedRow` without what the peer server's threads took (`srvServeSlots`).
* `memberUpAt_thread`: the started server's row has a thread token, that it can lend.
* `memberStartedRow_level1`, `memberServedRow_level1`: the premises `hU`, `hV` of `embed.Etcd.servePeers.wp_proof`.
Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.MemberStart

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

namespace etcd_dist

open Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

namespace Robust

open Perennial.EtcdGrove.Robust (MemberDur)
open Perennial.EtcdGrove.etcd_dist.Skel (memberNameD)

/-! ## The member -/

section member
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [main_sem : go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]


/-- **The started server's row lends its thread token.** -/
theorem memberUpAt_thread (au K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF) (lg : Loc) (γn : NetNames etcdDistGF)
    (id : w64) (lm : lease.Mode) (γl : GName) (high : List EntryModel)
    (df : Option (Loc → apply.AEnv etcdDistGF → IProp etcdDistGF)) (pub wt : Bool) (L : GooseLocalGS etcdDistGF) :
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    server.memberUpAt (GF := etcdDistGF) au K s ρ E₀ lg γn id lm γl false high (df := df) (pub := pub) (wt := wt) ⊢
      threadTok ∗ (threadTok -∗ server.memberUpAt au K s ρ E₀ lg γn id lm γl false high (df := df) (pub := pub) (wt := wt)) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro H
  iunfold server.memberUpAt at H
  icases H with ⟨%E, %cfg, %γw, %HE, H1, H2, H3, H4, H5, H6, H7, Hgo, Hrest⟩
  iunfold srvGoRes at Hgo
  icases Hgo with ⟨Hgo, Htok⟩
  iframe Htok
  iintro Htok
  iunfold server.memberUpAt
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact HE
  iunfold srvGoRes
  iframe H1 H2 H3 H4 H5 H6 H7 Hgo Htok Hrest

/-- **A thread token lends its level `1`.** -/
theorem threadTok_level1 (L : GooseLocalGS etcdDistGF) :
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    threadTok (GF := etcdDistGF) ⊢ levelTok 1 ∗ (levelTok 1 -∗ threadTok) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have h := threadBound_gt (GF := etcdDistGF)
  iintro H
  icases (threadTok_level0 (GF := etcdDistGF)).1 $$ H with ⟨H0, H⟩
  icases (threadTokFrom_succ (GF := etcdDistGF) 1 h).1 $$ H with ⟨H1, H⟩
  iframe H1
  iintro H1
  iapply (threadTok_level0 (GF := etcdDistGF)).2
  iframe H0
  iapply (threadTokFrom_succ (GF := etcdDistGF) 1 h).2
  iframe

/-- **A member whose peers are served**: `memberStartedRow` without the peer server's slots (see the file header). -/
def memberServedRow (c : ClusterNames) (d : Deployment) (i : Nat) (lm : lease.Mode) (au withRaft : Bool)
    (df : Option (Loc → apply.AEnv etcdDistGF → IProp etcdDistGF)) (pub wt : Bool)
    (L : GooseLocalGS etcdDistGF) (high : List EntryModel) (srv : Loc) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (lg : Loc) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF) (γl : GName), ⌜serveMemberAt c au withRaft ρ⌝ ∗ zapLoggerOk lg ∗
    server.memberUpAt au true srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl false high (df := df) (pub := pub) (wt := wt) ∗
    (srvReadyRecv srv ∗ srvReadyBoot srv ρ) ∗
    ∃ τ : SrvTr etcdDistGF, srvNetMember (memberNet c.net (dirD d) c.γ c.γk) srv (memberIdD d i) τ)

theorem memberServedRow_level1 (c : ClusterNames) (d : Deployment) (i : Nat) (lm : lease.Mode) (au withRaft : Bool)
    (df : Option (Loc → apply.AEnv etcdDistGF → IProp etcdDistGF)) (pub wt : Bool) (L : GooseLocalGS etcdDistGF) (high : List EntryModel) (srv : Loc) :
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    memberServedRow c d i lm au withRaft df pub wt L high srv ⊢
      levelTok 1 ∗ (levelTok 1 -∗ memberServedRow c d i lm au withRaft df pub wt L high srv) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro H
  iunfold memberServedRow at H
  icases H with ⟨%lg, %ρ, %E₀, %γl, %hc, #Hzl, Hup, Hrest⟩
  icases memberUpAt_thread _ _ _ _ _ _ _ _ _ _ _ _ _ _ L $$ Hup with ⟨Ht, Hup⟩
  icases threadTok_level1 L $$ Ht with ⟨H1, Ht⟩
  iframe H1
  iintro H1
  iunfold memberServedRow
  iexists lg, ρ, E₀, γl
  isplitr
  · ipureintro; exact hc
  iframe Hrest Hzl
  iapply Hup
  iapply Ht $$ H1

theorem memberStartedRow_level1 (c : ClusterNames) (d : Deployment) (i : Nat) (lm : lease.Mode) (au withRaft : Bool)
    (df : Option (Loc → apply.AEnv etcdDistGF → IProp etcdDistGF)) (pub wt : Bool) (L : GooseLocalGS etcdDistGF) (high : List EntryModel) (srv : Loc) :
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    memberStartedRow c d i lm au withRaft df pub wt L high srv ⊢
      levelTok 1 ∗ (levelTok 1 -∗ memberStartedRow c d i lm au withRaft df pub wt L high srv) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro H
  iunfold memberStartedRow at H
  icases H with ⟨%lg, %ρ, %E₀, %γl, %hc, #Hzl, Hup, Hrest⟩
  icases memberUpAt_thread _ _ _ _ _ _ _ _ _ _ _ _ _ _ L $$ Hup with ⟨Ht, Hup⟩
  icases threadTok_level1 L $$ Ht with ⟨H1, Ht⟩
  iframe H1
  iintro H1
  iunfold memberStartedRow
  iexists lg, ρ, E₀, γl
  isplitr
  · ipureintro; exact hc
  iframe Hrest Hzl
  iapply Hup
  iapply Ht $$ H1

end member

end Robust
end etcd_dist
end EtcdGrove
end Perennial
