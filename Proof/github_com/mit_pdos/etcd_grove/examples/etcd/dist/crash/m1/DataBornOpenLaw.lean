/- The born store's opening transaction on the caller's actual file and local context. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpenNew

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath)

section glue
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-B, I-F) **The born store's first open** (#92 7672396020). For the store's timeless WAL lower bounds, the rest arm at the open's view `(js, hs, hs)` and the pair view `(p, odb)`, the open's token `γo`, four
credits, the backend's cap `γc` at the opened data's stored index, the payload's tie at `odb = none`, and either the
fresh client's update (`openStep`, at a pre-`Create` datum) or (restart) a present backend with the stage closed, give
the first open's update over the payload `kbStageB c γc g.γb p`, whose output `Qu` the caller names from the `ropen`
view at `(p, some D)` and the client's committed update (or the restart's present backend).  -/
def bornOpenGlue.law : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (js : Ino) (hs : NamesH) (p : Option Nat) (odb : Option backend.Data) (D : backend.Data) (γo γc : GName)
    (Out : backend.Data → IProp GF) (gic gout : GName) (isRestart : Bool) (Q : DA → Unit → IProp GF),
    odb = some D ∨ (odb = none ∧ D = ∅) →
    ∀ (Qu : Option (Nat × Nat × Ino) × Ino → IProp GF),
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
    (∀ y, ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb) ∗ ghostVar g.γpv (1 : Qp).half (p, some D) ∗
        ((∃ d, Q d ()) ∨ ⌜isRestart = true ∧ odb ≠ none⌝) ⊢ Qu y) →
    (dataStoreB c img eqD L g γd γf WLb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none) ∗ ghostVar g.γpv (1 : Qp).half (p, odb) ∗
      tokQ γo ∗ £ 4 ∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) ∗ □ (⌜odb = none⌝ → dsKB c.γ p D D) ∗
      ((⌜preCreateB D⌝ ∗ osAUncX (L := atCtxD L) (fun d => iprop(dataAbsU γd (1 : Qp).half d ∗
            ⌜∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0⌝))
          (fun d _ => dataAbsU γd (1 : Qp).half (openStep d)) Q dataMB) ∨
       (⌜isRestart = true ∧ odb ≠ none⌝ ∗ □ bootClosed g.γb))
    ⊢ dataOpenUpdC (dataBkPath cfg) js hs D (kbStageB c γc g.γb p) (kbStageIC c g.γb) Out gic gout γo (gqOf γo) Qu
        (fun _ => iprop(True)))

end glue

end Perennial.EtcdGrove.etcd_dist.Skel
