/- Lean-first (no Rocq counterpart).

**C5 over layer 1's linked no-error `Create`** (milestone 1, the WAL group; d4 hSC, 2026-12-11): `walU_create_spec`
(`WalUInst.lean`) with its hypothesis `wal.Create.specNE` discharged by `walfs.wal.wp_CreateNE`
(`Proof/go_etcd_io/etcd/server/v3/storage/wal/Link.lean`, from `d4-walcreate-noerr` @ `ca2360be1d`) at the server's
codec (`walSrvP`, `walSrvMr`). What remains are the two trusted-model hypotheses `wp_CreateNE` takes, pending E's rulings
(#92 7629824180, 7630202916): `os.File.Write.specEmptyNE` (an empty `Write` on a writable fd, `models/os/model.go:340-346`,
which `fileutil.CreateDirAll`'s `IsDirWriteable` reaches) and `os.RemoveAll.specSubSNE` (`wal.go:114-118`'s
`RemoveAll(tmpdirpath)`). Both are trust-base gaps of the model, not etcd bugs (DECISIONS.md, 2026-12-11).

Linking tier: applies a linked result. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUInst
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.LawsHs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode Fs

section inst
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [inj : go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [_root_.Perennial.encoding.binary.Assumptions]
variable [_root_.Perennial.bufio.Assumptions]
variable [syscall.Assumptions]
variable [_root_.Perennial.errors.Assumptions]
variable [os.Assumptions]
variable [_root_.Perennial.internal.filepathlite.Assumptions]
variable [_root_.Perennial.internal.stringslite.Assumptions]
variable [_root_.Perennial.path.filepath.Assumptions]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [_root_.Perennial.fmt.Assumptions]
variable [go_uber_org.zap.Assumptions]
variable [go_uber_org.zap.internal.pool.Assumptions]
variable [go_uber_org.zap.zapcore.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [go_etcd_io.etcd.pkg.v3.crc.Assumptions]
variable [hash.crc32.Assumptions]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [models_lab.pbcodec.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [go_etcd_io.etcd.pkg.v3.pbutil.Assumptions]
variable [_root_.Perennial.strings.Assumptions]
variable [_root_.Perennial.time.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [_root_.Perennial.io.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
include sem wal_sem inj

/-- **C5 at the skeleton's statement, over `walfs.wal.wp_CreateNE`**: the two model hypotheses at every generation. -/
theorem walU_create_specL
    (hWE : ∀ (L0 : GooseLocalGS GF), letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L0⟩;
      ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.File.Write.specEmptyNE (GF := GF) (hG := ⟨G, atCtx L0⟩))
    (hRA : ∀ (L0 : GooseLocalGS GF), letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L0⟩;
      ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.RemoveAll.specSubSNE (GF := GF) (hG := ⟨G, atCtx L0⟩))
    (ℓ : WalLoc) (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdir : cfg.DedicatedWALDir' = ℓ.dir) :
    walU.Create.spec (hG := ⟨G, atCtx L⟩) (FW ℓ L) cfg := by
  refine walU_create_spec ?_ ℓ L hL cfg hdir
  intro L0
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L0⟩
  intro _ _ _ _
  -- the server codec reads hard states as raft's (`walSrvP_hsIn`), so its nil law is `walRaftP_nil`
  exact walfs.wal.wp_CreateNE walSrvP walSrvMr walRaftP_nil (hWE L0) (hRA L0)

end inst

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
