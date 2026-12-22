/-
The package fact of `client/pkg/v3/fileutil` (the part's translation, with bodies), read-only for good:

* `linuxLockFile`, `linuxTryLockFile` (lock_linux.go): `flockLockFile`/`flockTryLockFile` as declared,
  replaced by `ofdLockFile`/`ofdTryLockFile` by its `init` when the `F_OFD_GETLK` probe on fd 0
  succeeds. The probe's result is any errno in the model (`syscall.FcntlFlock`'s, F_OFD_GETLK:
  `ArbitraryInt`; `syscall.FcntlFlock.wp_proofGetlk`), so the fact allows **both** (`ofd`, a boolean, the
  same for the two variables);
* `wrlck` (lock_linux.go): the write-lock description `{Type: F_WRLCK, Whence: SEEK_SET, Start: 0,
  Len: 0}` (the other fields zero: `Pid` 0, which `F_OFD_SETLK` needs);
* `ErrLocked` (lock.go:22 at the fork's `319645612`, `errors.New("fileutil: file already locked")`): an
  `*errors.errorString` (its type since pinE walerr, 2026-12-16) whose `Error()` returns (`errOk`).

Its `wp_initialize'`: `Init.lean` (`etc/gen-init.py`, `LFS_SPECIAL`). WAL package init, 2026-11-13.
It imports only the instances of `fileutil`'s own imports (until 2026-12-17 it imported the WAL's
`DepsPkgInit`, which brings in the main raft, so no part redeclaring raft could import it).
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.bufio.PkgInit
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.PkgInit
public import Proof.go_uber_org.zap.PkgInit
public import Proof.golang_org.x.sys.unix.PkgInit
public import Proof.os.PkgInit
public import Proof.path.filepath.PkgInit
public import Proof.syscall.PkgInit
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.errors
public import Perennial.Proof.fmt
public import Perennial.Proof.io
public import Perennial.Proof.sort
public import Perennial.Proof.strings
public import Perennial.Proof.time
public import Spec.fmt.ErrorfErrs

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section fns
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

namespace EtcdGrove

/-- The lock functions `fileutil` uses: OFD locks (`ofd`) or `flock`'s. -/
def fileutil.lockFn (ofd : Bool) : GoFunc :=
  functions (if ofd then go_etcd_io.etcd.client.pkg.v3.fileutil.ofdLockFile
    else go_etcd_io.etcd.client.pkg.v3.fileutil.flockLockFile) []

/-- The try-lock functions `fileutil` uses: OFD locks (`ofd`) or `flock`'s. -/
def fileutil.tryLockFn (ofd : Bool) : GoFunc :=
  functions (if ofd then go_etcd_io.etcd.client.pkg.v3.fileutil.ofdTryLockFile
    else go_etcd_io.etcd.client.pkg.v3.fileutil.flockTryLockFile) []

end EtcdGrove

end fns

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace EtcdGrove

/-- `fileutil`'s fact: the lock functions (both OFD's or both `flock`'s), the write-lock description
and `ErrLocked`, read-only. -/
abbrev fileutil.fileutilInit : IProp GF :=
  iprop((∃ ofd : Bool,
      globalAddr go_etcd_io.etcd.client.pkg.v3.fileutil.linuxLockFile ↦□ fileutil.lockFn ofd ∗
      globalAddr go_etcd_io.etcd.client.pkg.v3.fileutil.linuxTryLockFile ↦□ fileutil.tryLockFn ofd) ∗
    (∃ w : syscall.Flock_t, globalAddr go_etcd_io.etcd.client.pkg.v3.fileutil.wrlck ↦□ w ∗
      ⌜w.Type' = W16 1 ∧ w.Whence' = W16 0 ∧ w.Start' = W64 0 ∧ w.Len' = W64 0 ∧ w.Pid' = W32 0⌝) ∗
    (∃ e : GoInterfaceOk, ∃ x : Loc, ⌜e = ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩⌝ ∗
      globalAddr go_etcd_io.etcd.client.pkg.v3.fileutil.ErrLocked ↦□ GoInterface.ok e ∗ errOk e))

end EtcdGrove

namespace go_etcd_io.etcd.client.pkg.v3.fileutil

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil :=
  define_is_pkg_init EtcdGrove.fileutil.fileutilInit
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.client.pkg.v3.fileutil

end init

end Perennial
