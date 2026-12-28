/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): Theorem A's first class over the K1-based realization** (design §4, §7;
`robust/ThmA.lean`'s `etcdBootCOff_R`). The member-disk interface of each member is `ImgR.I` (`FacadeImage.lean`,
the disk at rest over K1's node), its laws (2), (3), (5) are proved there (`imgR_boot`, `imgR_crash`,
`imgR_restCrash`) from the components' K3 obligations (`ImgR.Specs`) and K1's lemmas; (1), (2) at a fresh disk and
(3) of a fresh-booted generation from the fresh path's (`FreshSpecs`, `FacadeFresh.lean`); (4) `newServer` and the
relation of the facade's image to K1's (`RecRel`) are the hypotheses left. `laws_imgR` assembles `MemberDiskI.Laws`; `etcdBootCOff_img` is A's body for the first class over it.

Linking (a `*Linked` module): it applies `ThmA`'s linking theorem `etcdBootCOff_R`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)

section thm

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **What member `i`'s realization needs besides its components' K3 obligations** (the hypotheses of A's instance):
the components' specs at an image and the committed-log law; the facade's image is K1's (`rel`); the fresh path's
specs (`FreshSpecs`: (1), (2) at `.fresh`, (3) of a fresh-booted generation); (4) `newServer` and (6) `start` at
the realization with its built row `ImgR.IB` (batch 3, L8). -/
structure ImgR.Hyps [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (au : Bool := false) (lm : lease.Mode := .none)
    (Addr : IProp etcdDistGF := memberAddrD c d i)
    (df : Option (GooseLocalGS etcdDistGF → Loc → apply.AEnv etcdDistGF → IProp etcdDistGF) := none)
    (pub : Bool := decide (lm ≠ .none)) (stop : Bool := false) : Prop where
  specs : R.Specs
  cmp : Clb_cmp.law R.K.P R.K.Clb
  rel : ∀ x m, R.RecRel (.image x) m → ∃ σ D, m = .image σ D
  /-- (1), (2) at a fresh disk and (3) of a fresh-booted generation: K2-boot's fresh path (`FacadeFresh.lean`). -/
  fr : FreshSpecs R c d bl i lm
  newServer : Robust.MemberDiskI.newServer.law (ImgR.IB R) c d bl i lm au Addr df.isSome
  /-- (6) `start` (K3, batch 3 L8; I-F, I-R, I-W, I-B; `etcdserver/server.go:531`): a crash-aware `EtcdServer.Start`
  from `builtI`'s row, one row at every disk state (a first start's fresh keep's handover, `fresh_handover`, runs at
  the end of `NewServer`, before the raft loop's first `Ready`); `start_of_E` gives it from the crash-mode `Start`. -/
  -- (#102 item 6, 2026-12-22) at `wt = false`: the image realization's start is lent, its stop request `srvStopReq`
  start : Robust.MemberDiskI.start.law (ImgR.IB R) c d bl i au lm df pub (wt := false) (stop := stop)

/-- The hypotheses at another member's stop setting: only (6) `start` reads it (#102 item 6, 2026-12-24). -/
theorem ImgR.Hyps.withStop [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    {R : ImgR etcdDistGF} {c : ClusterNames} {d : Deployment} {bl : List LogEntry} {i : Nat}
    (h : ImgR.Hyps R c d bl i) {stop : Bool}
    (hst : Robust.MemberDiskI.start.law (ImgR.IB R) c d bl i (wt := false) (stop := stop)) :
    ImgR.Hyps R c d bl i (stop := stop) :=
  { specs := h.specs, cmp := h.cmp, rel := h.rel, fr := h.fr, newServer := h.newServer, start := hst }

/-- **The interface's laws for the realization** (`MemberDiskI.Laws`): (2) `imgR_boot`, (3) `imgR_crash`, (5)
`imgR_restCrash` at the deployment's crash premise `etcdCQ`; (1) and (4) from the hypotheses. -/
theorem laws_imgR [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    {au : Bool} {lm : lease.Mode} {Addr : IProp etcdDistGF}
    {df : Option (GooseLocalGS etcdDistGF → Loc → apply.AEnv etcdDistGF → IProp etcdDistGF)} {pub stop : Bool}
    (h : ImgR.Hyps R c d bl i au lm Addr df pub stop) :
    Robust.MemberDiskI.Laws (ImgR.IB R) c d bl i au lm Addr df pub (wt := false) (stop := stop) := by
  exact {
    first := imgR_first R c d bl i h.fr Addr
    firstNames := fun _ => imgR_first_names R c d bl i h.fr Addr
    boot := imgR_boot R h.specs (memberClD c d bl) (memberIdD d i) h.rel (imgR_bootFresh R c d bl i h.fr)
    crash := imgR_crash R h.specs h.cmp etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1)
      (imgR_freshCrash R c d bl i h.fr (imgR_runCrash_law R h.specs h.cmp etcdCQ (fun _ _ h => h.2)))
    restCrash := imgR_restCrash R h.specs (memberClD c d bl) etcdCQ (fun _ _ h => h.2)
    newServer := h.newServer
    start := h.start }

/-- **Theorem A's first class over the K1-based realization** (`etcdBootCOff_R` at `ImgR.I`): A's body for every
family of realizations whose hypotheses hold, with the canonical dist `Serve`. -/
theorem etcdBootCOff_img [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (hlegacy : d.NoMaint) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") (hhost : netutil.GetDefaultHost.law) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
    ∀ (Rf : NetProtoGS → List LogEntry → ClusterNames → Nat → ImgR etcdDistGF),
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), Robust.MemberDiskI.StartOk c d boot →
      ImgR.Hyps (Rf π boot c i) c d boot i (stop := d.mayStopAt i)) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
      Serve_dist.specCanonOffNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
    -- (#99 boot9) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds` (the landing gate)
    (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) →
    -- (mainarm, 2026-12-28) each member's other arm, etcd's own main, over this realization (`EtcdMainArm.lean`): open
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), Robust.MemberDiskI.StartOk c d boot →
      Robust.EtcdMainArm (ImgR.IB (Rf π boot c i)) c d (d.withClientPlan d) boot i none (memberAddrD c d i)) →
      ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (clients d σc ++ nodeMachines d σn)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G hb Rf hH hServe hCL hEM
  exact etcdBootCOff_R d Hd hlegacy Hcls σs σc σn Hp Hfips Hmux hhost hb (fun π boot c i => ImgR.IB (Rf π boot c i))
    (fun boot c i hok => laws_imgR (Rf _ boot c i) c d boot i (hH boot c i hok)) (fun _ _ => rfl) hServe hCL hEM

end thm

end Skel
end etcd_dist
end EtcdGrove
end Perennial
