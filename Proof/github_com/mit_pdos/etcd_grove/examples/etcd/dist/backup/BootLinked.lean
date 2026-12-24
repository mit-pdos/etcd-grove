/- A fresh backup process runs the translated initializer. Its imports
include etcdutl's snapshot package, the resource needed by backup.Run. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.InitLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.PkgTable
public import Proof.runtime.InitEmpty

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem backupRegQsOk : prometheus.regQsOk backup.regQs :=
  prometheus.regQsOk_of_keys _ _ rfl (by decide +kernel) (by decide +kernel)

variable [GooseExts] [GoGlobalContext] [GooseSemantics] [GooseInterp]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [backup.Assumptions] [_root_.Perennial.errors.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- Allocate the registration rights for backup's imports and initialize
the package from the empty Go package state. -/
theorem wp_backupInitialize (hfips : crypto.fips140.GodebugFips140Off)
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"") :
    {{ ownGoState (∅ : GMap GoString Bool) }}
      (App (Val backup.initialize') (Val #()))
    {{ RET #(); isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot }} := by
  iintro %Φ Hgs HΦ
  iapply wp_fupd
  imod prometheus.regKeys_alloc (GF := GF) backup.regQs backupRegQsOk with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS GF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := GF) backup.regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (backup.getIsPkgInit (GF := GF)) $$ Hgs
  wp_apply (backup.wp_initialize' hfips hbinlog _ backup.getIsPkgInit_wf)
    $$ [$Hown $Hns] as ⟨-, #Hbackup⟩
  imodintro
  iapply HΦ
  iPkgInit

end Perennial.EtcdGrove.etcd_dist
