/- The server and etcdutl initializers share the same process's registration
rights and package state. This wrapper sequences the two translated calls. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.InitLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.InitLinked

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.SnapshotInit
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib
open go_etcd_io.etcd.etcdutl.v3

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The four registering imports of etcdutl are auth, membership, backend and WAL.
Each occurs in that order in the server's registration list. -/
theorem regQs_sublist : snapshot.regQs.Sublist etcdstart.regQs := by
  unfold snapshot.regQs etcdstart.regQs
  apply List.Sublist.cons_cons
  apply List.Sublist.cons
  apply List.Sublist.cons_cons
  iterate 8 apply List.Sublist.cons
  apply List.Sublist.cons_cons
  apply List.Sublist.cons
  apply List.Sublist.cons_cons
  exact .slnil

theorem regQsOk : prometheus.regQsOk etcdstart.regQs :=
  prometheus.regQsOk_of_keys _ _ rfl (by decide +kernel) (by decide +kernel)

variable [GooseExts] [GoGlobalContext]

def initialize' : val :=
  LamV BAnon (Seq (App (Val etcdstart.initialize') (Val #()))
    (App (Val snapshot.initialize') (Val #())))

variable [GooseSemantics] [GooseInterp]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [etcdstart.Assumptions] [snapshot.Assumptions] [_root_.Perennial.errors.Assumptions]
variable [prometheus.PromRegGS GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- Both calls preserve the resource list, including the state of imports
already initialized by the first call. -/
theorem wp_initialize'_res (hfips : crypto.fips140.GodebugFips140Off)
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (getInit : GoString → IProp GF)
    (hstart : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart getInit)
    (hsnap : GetIsPkgInitProp pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot getInit) :
    {{ ownInitResL getInit (regResL (GF := GF) etcdstart.regQs) }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitResL getInit (regResL (GF := GF) etcdstart.regQs) ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot }} := by
  iintro %Φ Hown HΦ
  unfold initialize'
  wp_call
  wp_apply (etcdstart.wp_initialize'_res hfips hbinlog getInit hstart)
    $$ Hown as ⟨Hown, #Hstart⟩
  iapply (initResL_sub getInit (regResL (GF := GF) etcdstart.regQs)
    (regResL (GF := GF) snapshot.regQs) (List.Sublist.map _ regQs_sublist)
    _ _ (snapshot.wp_initialize'_res hfips hbinlog getInit hsnap)) $$ Hown
  inext
  iintro ⟨Hown, #Hsnap⟩
  iapply HΦ
  iframe Hown Hstart Hsnap

/-- A single grant of registration rights suffices for both initializers. -/
theorem wp_initialize' (hfips : crypto.fips140.GodebugFips140Off)
    (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (getInit : GoString → IProp GF)
    (hstart : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart getInit)
    (hsnap : GetIsPkgInitProp pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot getInit) :
    {{ ownInitializing getInit ∗ prometheus.regsFree (GF := GF) etcdstart.regQs }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing getInit ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot }} :=
  wp_init_of_regResL _ _ _ _ (wp_initialize'_res hfips hbinlog getInit hstart hsnap)

end Perennial.EtcdGrove.etcd_dist.SnapshotInit
