/- Lean-first (no Rocq counterpart).
# B4-R item 5: the slot's `.restart false o` contents across a crash (2026-12-05, statement only)

`srvKeepRF_crash.law` states what the crash-side of B4-R (`memberFirstCrashR.law`'s restart arm, once `srvKeepAt`'s
`.restart false o` arm is `srvKeepRF`, with R4) needs of the slot's contents: at a crash of the generation `L`, the
contents `srvKeepRF` with the crash law's credit, `crashed`, the crash rest, the id issuer's crash start and the new
generation's `osInv` give the next start's image in keep form (`srvCrashImageK`) at `L'`, with the restart's facts at
a fresh storage registry, at a writer `ρo` the slot's key holds of. The route (`notes/etcd-crash-b4r.md`, START HERE):
the WAL row's crash (the WAL files at `Hs` back exactly: gap 3, waiting on #50's decision on `pur`), the tree's split
(`treeSplitKW`), the backend row's phases (`bkRowNext.law`), the snapshot directory (`snapDir_crash_law_holds`), raft's
vacancy (`nodeCrash`), the image rows from the payload `srvKBW` at the data the crash leaves (`bkImgAny`), and
`snapRowB2` from `walSnapDur`.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.TreeSplitK

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK
open Iris Iris.BI Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [Hi : HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The slot's `.restart false o` contents across a crash** (B4-R item 5; statement, to be proved): at a crash of
`L` into `L'` (the crash premise `Q` giving W1, `hQ`, and bbolt's, `hA1`), `srvKeepRF` (the slot's contents at the
raft names `γ`, member `id`, data directory `dd`, raft state `Sr`, key `kr`, backend opened or not `o`), the crash
law's later credit, `crashed`, the crash rest with nothing taken yet, the id issuer's crash start and the new
generation's `osInv` give, at `L'`: a writer `ρo` the key holds of (`srvKeyAt kr (.restart false o) ρo γm Dn`), the
raft names `γ'` at a fresh storage registry, and the request names `ρ` (`ρo` with raft's at `γ'`), with the restart's
facts at `(γ', ρ)` and the image in keep form (`srvCrashImageK γ' ρ id dd`). `memberRestartK`'s content, but
`kvCongr`, which the caller takes from `memberKrOk` at `kr`. -/
def srvKeepRF_crash.law (Q : OsState → OsState → Prop) : Prop :=
  (∀ st st', Q st st' → WalFs.W1 walCodec st st') → (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
  ∀ (L L' : GooseLocalGS GF) (V' : Hist) (γ : SrvRaft) (id : w64) (dd : GoString) (Sr : RaftState)
    (kr : SrvKeepKey GF) (o : Bool),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    (⊢ srvKeepRF (hG := ⟨G, etcd_dist.atCtx L⟩) γ id dd Sr kr o -∗ £ 1 -∗
      crashed (hC := (etcd_dist.atCtx L).goose_crashGS) -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := etcd_dist.atCtx L)) (gooseIdIssueGS (L := etcd_dist.atCtx L')) -∗
      osInv (L := etcd_dist.atCtx L') ={⊤}=∗
      ∃ (ρo : ReqNames) (γm : GName) (Dn : Data) (r : GName),
        ⌜srvKeyAt kr (.restart false o) ρo γm Dn⌝ ∗
        etcdstart.memberRestartFacts (hG := ⟨G, etcd_dist.atCtx L'⟩) { γ with reg := r }
          { ρo with rd := { ρo.rd with raft := ⟨{ γ with reg := r }, [], W64 0⟩ } } id ∗
        srvCrashImageK (hG := ⟨G, etcd_dist.atCtx L'⟩) { γ with reg := r }
          { ρo with rd := { ρo.rd with raft := ⟨{ γ with reg := r }, [], W64 0⟩ } } id dd)

end law

end crashK
end EtcdGrove
end Perennial
