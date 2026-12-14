/- Lean-first (no Rocq counterpart).

I-B, I-F, I-L. **The born data store's selected fresh facade `FDBSel`** (W02 fresh bootstrap walk, #92 7695358265):
`FDB` (`DataBornFreshUI.lean`) with the guarded selected opener's handles in place of the unselected ones, so that the
fresh walk (`bootstrap.wp_freshWalk`, generic in its `DataUI`) opens through `m1/FreshBackendSelLinked`:
* `backendU … false`: the guarded handle `backendBSelG` at the writer link `Lk` (`⌜∃ lw γl, Lk = writerLink
  (srvLink γr.raft.raft lw) γr k0 γl⌝`, also in `openLinkU`); `backendU … true`: `backendBSel … true`, what
  `Finalize` releases the guard into (the guard ends at `Finalize`);
* `openCertU`: `openCertB` (the torn first `Save`'s `bootstrapBackend(cfg, true)`, `walU.backendHard.spec`, opens through
  it) with `openCertBSelG` (the guarded opener's certificate, for its stages `1 ≤ n`, an explicit input);
* `openLinkU`: `openLinkB` with the link the writer link at the read names (ledger "`bootFreshK.law` names the writer
  link": the law's premise, so the selected seam builds it from the law's `openLinkB`).
Every other field is `FDB`'s.

Defs tier: definitions only. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornBackendSel

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD)

section fdbSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F, I-L. **The selected handle of the open backend** (`FDBSel.backendU`): before `Finalize` the guarded
`backendBSelG` at the writer link `Lk` is; after it, `backendBSel … true`. -/
def backendUSel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (WLb : GName → Nat → IProp GF)
    (γd : GName) (bkl : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Bool → IProp GF
  | true => backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg true WLb
  | false =>
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
    iprop(∃ lw γl : GName, ⌜Lk = writerLink (srvLink γr.raft.raft lw) γr k0 γl⌝ ∗
      backendBSelG c img eqD p L γd bkl lw γl γr k0 Ir cfg WLb)

/-- I-L. **The selected open's link requirement** (`FDBSel.openLinkU`): `openLinkB` at a writer link. -/
def openLinkSel (c : DataNU) (L : GooseLocalGS GF) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(openLinkB c L Lk γr k0 ∗ ⌜∃ lw γl : GName, Lk = writerLink (srvLink γr.raft.raft lw) γr k0 γl⌝)

instance openLinkSel_persistent (c : DataNU) (L : GooseLocalGS GF) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) :
    Persistent (openLinkSel (G := G) c L Lk γr k0) := by
  unfold openLinkSel; infer_instance

/-- I-B, I-F, I-L. **The born store's selected fresh `DataUI`** (see the file header). -/
def FDBSel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    DataUI GF :=
  { FDB c img eqD p L WLb with
    backendU := fun γd bkl Lk γr k0 Ir cfg fin => backendUSel c img eqD p L WLb γd bkl Lk γr k0 Ir cfg fin
    openCertU := fun γd => iprop(openCertB c L γd ∗ openCertBSelG c L γd)
    openLinkU := openLinkSel c L
    openLinkU_persistent := openLinkSel_persistent c L }

/-- I-L. Selected open's link requirement pinned to the caller's exact `lw` (`FDBSelFreshRt.openLinkU`). -/
def openLinkSelAt (lw : GName) (c : DataNU) (L : GooseLocalGS GF) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(openLinkB c L Lk γr k0 ∗ ⌜∃ γl : GName, Lk = writerLink (srvLink γr.raft.raft lw) γr k0 γl⌝)

instance openLinkSelAt_persistent (lw : GName) (c : DataNU) (L : GooseLocalGS GF) (Lk : TLink GF)
    (γr : ReadNames) (k0 : Nat) : Persistent (openLinkSelAt (G := G) lw c L Lk γr k0) := by
  unfold openLinkSelAt; infer_instance

/-- I-B, I-F, I-L. Selected handle of the open backend at `ciSavedFresh` + `bootSeal gBoot 0` + `freshRtMeta`,
pinned to the caller's exact `lw` (ignores `Ir` internally, fixing `freshRtMeta`'s `Ir` to `True` to match
`NewServer.wp_specFreshKFreshRt`'s default). -/
def backendUSelFreshRt (lw : GName) (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (WLb : GName → Nat → IProp GF)
    (γd : GName) (bkl : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (_Ir : BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Bool → IProp GF
  | true => backendBSelFreshRt c img eqD p L γd bkl lw Lk γr k0 (fun _ => iprop(True)) cfg true WLb
  | false =>
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
    iprop(∃ γl : GName, ⌜Lk = writerLink (srvLink γr.raft.raft lw) γr k0 γl⌝ ∗
      backendBSelGFreshRt c img eqD p L γd bkl lw γl γr k0 (fun _ => iprop(True)) cfg WLb)

/-- I-B, I-F, I-L. Born data store's selected fresh `DataUI` at `ciSavedFresh` + `bootSeal gBoot 0` + `freshRtMeta`,
pinned to the caller's exact `lw`. -/
def FDBSelFreshRt (lw : GName) (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    DataUI GF :=
  { FDB c img eqD p L WLb with
    backendU := fun γd bkl Lk γr k0 Ir cfg fin => backendUSelFreshRt lw c img eqD p L WLb γd bkl Lk γr k0 Ir cfg fin
    openCertU := fun γd => iprop(openCertB c L γd ∗ openCertBSelGFreshRt c L γd)
    openLinkU := openLinkSelAt lw c L
    openLinkU_persistent := openLinkSelAt_persistent lw c L }

end fdbSel

end Perennial.EtcdGrove.etcd_dist.Skel
