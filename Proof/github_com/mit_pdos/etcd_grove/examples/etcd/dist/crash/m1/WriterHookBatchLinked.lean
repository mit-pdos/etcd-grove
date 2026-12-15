/- I-L. Ordinary apply batches preserve the logical names of the selected writer. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHookNames
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyAll

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The batch's `beSucc` postcondition preserves all names except the physical
ones. Record this fact alongside the hook for the next snapshot job. -/
theorem wp_batch_withNames (δ : ApplyNames)
    {lent : Option (SrvLent GF)} {links : ReadNames → Nat → GName → TLink GF}
    {prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF}
    {qo : Option Qp} {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMsc : Cluster → TMFam GF} {TMsch : Cluster → ApplyNames → TMFam GF}
    {be : Loc → apply.AEnv GF → GName → IProp GF}
    {Chan : ApplyNames → GName → apply.KChan GF}
    (hBatch : EtcdServer.applyAll.specBatch (GF := GF) (hG := hG)
      lent links prs qo CIPc Tripc HkS TMsc be Chan TMsch) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG)
      lent links prs qo CIPc Tripc (hookWithNames δ HkS) TMsc be Chan TMsch := by
  intro s γ ci TM C E ρ γr k0 b ep ap es ents ms f0 rac nc st ai at0 a t cs x sa A mst γs γp dv γnc
    w nk q γn rt n rp g rtm hrt hbe
  iintro %Φ ⟨Hpkg, Hrtm, Hfacts, Hsrv, Hrest⟩ HΦ
  icases (isServerC_withNames δ C s γ ci TM E ρ γr (links γr k0 ρ.lw)
    (prs γr k0 γ.ph.ls) (CIPc γr.raft.raft.cl) HkS (TMsc γr.raft.raft.cl) (TMsch γr.raft.raft.cl)).1 $$ Hsrv with ⟨%hγ, Hsrv⟩
  iapply (hBatch s γ ci TM C E ρ γr k0 b ep ap es ents ms f0 rac nc st ai at0 a t cs x sa A mst γs γp
    dv γnc w nk q γn rt n rp g rtm hrt hbe) $$ [Hpkg Hrtm Hfacts Hsrv Hrest]
  · iframe Hpkg Hrtm Hfacts Hsrv Hrest
  iintro !> ⟨%γ', %TM', %E', %b', %st', %ai', %at', %a', %t', %cs', %g', %hsucc,
    Hrtm, Hcursor, Hcfg, Hnode, Hsrv, Hrest⟩
  iapply HΦ
  iexists γ', TM', E', b', st', ai', at', a', t', cs', g'
  isplitr; · ipureintro; exact hsucc
  iframe Hrtm Hcursor Hcfg Hnode Hrest
  iapply (isServerC_withNames δ C s γ' ci TM' E' ρ γr (links γr k0 ρ.lw)
    (prs γr k0 γ'.ph.ls) (CIPc γr.raft.raft.cl) HkS (TMsc γr.raft.raft.cl) (TMsch γr.raft.raft.cl)).2
  iframe Hsrv
  ipureintro
  exact beSucc_withNames hγ hsucc

end Perennial.EtcdGrove
