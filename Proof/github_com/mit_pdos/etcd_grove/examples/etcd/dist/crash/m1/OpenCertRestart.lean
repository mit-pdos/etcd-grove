/- Lean-first (no Rocq counterpart). I-B, I-L, I-F. **The restart opener's certificate contract (`openCertBR`)
giving `bootOpenLawR` and `bootOpenLawRF` at `Pr := srvPr`** (W06 `hBootOpen`, 2026-12-13; restart twin of
`OpenCertLaw.lean`).

`bornRestartBootOpenLaw` at `Pr := True, Hk := True` is strictly unprovable because `openSeedMd` (`kbStageB`) must
certify every future commit with `dbCertS c.γ none S`, which needs the real `srvPr` and hook certificate `Hk`
(codex-1 #92 7682413327: "`hBootOpen` at True/True is the same writer problem as fresh `hCert` and needs the same
fix").

* `openCertBR c L`: the restart twin of `openCertB` (`DataBornFreshUI.lean`), replacing `bornPinD` / `gnAtB` /
  `bkImage.bkPreImage D` with `bootClosed γb` (no pre-Create window on restart; `3 ≤ n` already holds) and
  exposing `kvInv γr.raft γr.kv` + `γr.kv.lt.mt = c.γ.mt` (available on restart).
* `bootOpenLawRF_of_const`: a constant mode family `fun _ => md` satisfies `bootOpenLawRF` directly from
  `bootOpenLawR`.
* `openCertBR_bootOpenLawR` / `openCertBR_bootOpenLawRF` / `openCertBR_bootOpenLawRF_fam`: from `openCertBR`,
  `bootClosed γb`, `srvImageM γr.raft.raft (metaIdx D) D`, `srvRaftLogInv`, `kvInv`, `bootLinkCert Lk γr k0`
  (at `P := bootP (storage.openLimit cfg)`), derives `bootOpenLawR` and `bootOpenLawRF` (for both a constant
  `openSeedMd` and any `is`-indexed `openSeedMd` family) at `Pr γ := srvPr γr k0 γ.ph.ls` and
  `HkOk := fun _ => True`, using `ilCert_live_first` (valid at any `π0.m0.1` since `γr.raft.ai0 = 0`),
  `srvFloor_seed`, and `OpenSeed.srvPr_recv` (at `bootKB_P_eq`).

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD)

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-F. **The restart opener's certificate** (twin of `openCertB` in `DataBornFreshUI.lean`, replacing
`bornPinD` / `gnAtB` / `bkImage.bkPreImage D` with `bootClosed γb` and exposing `kvInv`): at a born stage `γb`
already closed (`3 ≤ n`), selects `Hk` with `hooksOk` and `liveStageR` at `openSeedPr`. -/
def openCertBR (c : DataNU) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(□ ∀ (γb : GName)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (P : BParams) (W : IProp GF) (γA : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF)
      (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
      (bh ci lgh : Loc) (γr : ReadNames) (k0 : Nat) (D : backend.Data),
    bootClosed γb -∗
    ⌜ciKeys P ∧ storage.hooksParams P ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧
      metaIs D π0.m0 ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧
      γr.kv.c0 = W64 0 ∧ γr.kv.lt.mt = c.γ.mt⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (srvCIP c.cl γA.reg γA.dn) -∗
    srvTermPos c.cl -∗
    inv applyN (consInv γA TRow.triv Lk) -∗
    srvRaftLogInv (GF := GF) γr.raft -∗
    kvInv (GF := GF) γr.raft γr.kv -∗
    □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) -∗
    □ (∀ γB : BNames, lkCertW (γA.withPh (futPhys π0 γB)) Lk (openSeedPr γr k0 π0 γB)
      (fun v m => iprop(∃ B : List EntryModel, srvRLogLb (GF := GF) γr.raft B ∗
        ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝))) ={⊤}=∗
    ∃ Hk : BNames → backend.Data → IProp GF,
      hooksOk P (fun _ => W) (openSeedPk c.cl γA π0 P Ir Q) (storage.hooksIface bh)
        (openSeedPr γr k0 π0) Hk ∗
      □ (∀ γB : BNames, liveStageR c γb γB P W
        (openSeedPk c.cl γA π0 P Ir Q γB) (openSeedPr γr k0 π0 γB) (Hk γB)))

instance openCertBR_persistent (c : DataNU) (L : GooseLocalGS GF) :
    Persistent (openCertBR (G := G) c L) := by
  unfold openCertBR; infer_instance

end law

section hkRow
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. Pure two-operation freeze-certificate producer property for `Hk` at `(P, γr, k0, m0)`
(giving both halves of `srvHkRow` / `srvFreezeCert_of` / `freezeCert_all` at `m0 = γA.ph.m0.1`,
so callers can specialize `srvFreezeCertQ` at any fraction `q` without hardwiring `openSeedHk`). -/
def srvHkRowProp (P : BParams) (γr : ReadNames) (k0 : Nat) (m0 : w64) (Hk : Data → IProp GF) : Prop :=
  (⊢ iprop(□ (∀ (S : Data) (mm : MetaCI), ⌜metaIs S mm⌝ -∗
      □ ilCert γr k0 (uint.nat m0) (rbData P S) mm.1 -∗ □ Hk S))) ∧
  (⊢ iprop(□ (∀ (st1 st' : BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hk st1.S -∗ □ Hk st'.S)))

end hkRow

section selLaw
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-F. **Selected-owner restart opener's certificate** (live-only `liveStageR` at `srvHk`):
unlike `openCertBR`, asks neither for `hooksOk` (discharged by `WriterHooks.openSeed_hooksWriter`) nor for
`applyRetired` (discharged by `SrvLentPending.writer_pending_commit` + `kbIcMR`'s `∃ path, γB.db.ns = dbNs path`
guard). Only the live-commit `liveStageR` obligation at `srvHk` remains. -/
def openCertBRSel (c : DataNU) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(□ ∀ (γb : GName)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (P : BParams) (W : IProp GF) (γA : ApplyNames) (π0 : ApplyPhys)
      (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
      (bh ci lgh : Loc) (γr : ReadNames) (k0 : Nat) (L0 : TLink GF) (γl : GName) (D : backend.Data),
    bootClosed γb -∗
    ⌜ciKeys P ∧ storage.hooksParams P ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧
      metaIs D π0.m0 ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧
      γr.kv.c0 = W64 0 ∧ γr.kv.lt.mt = c.γ.mt⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (srvCIP c.cl γA.reg γA.dn) -∗
    srvTermPos c.cl -∗
    inv applyN (consInv γA TRow.triv (writerLink L0 γr k0 γl)) -∗
    srvRaftLogInv (GF := GF) γr.raft -∗
    kvInv (GF := GF) γr.raft γr.kv -∗
    □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) ={⊤}=∗
    □ (∀ γB : BNames,
      ⌜∃ path : GoString, γB.db.ns = dbNs path⌝ -∗
      liveStageR c γb γB P W
        (openSeedPk c.cl γA π0 P Ir Q γB)
        (openSeedPr γr k0 π0 γB)
        (srvHk γr k0 (uint.nat π0.m0.1) P)))

instance openCertBRSel_persistent (c : DataNU) (L : GooseLocalGS GF) :
    Persistent (openCertBRSel (G := G) c L) := by
  unfold openCertBRSel; infer_instance

end selLaw

end Skel
end etcd_dist
end EtcdGrove
end Perennial
