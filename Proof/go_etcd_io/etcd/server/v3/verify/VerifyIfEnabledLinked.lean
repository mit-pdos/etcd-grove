/- The storage check at the end of snapshot restore is conditional on
ETCD_VERIFY. The client package's usual EtcdVerifyOff predicate leaves
the storage_wal option open, so use the process's actual environment. -/
module

public import Proof.go_etcd_io.etcd.server.v3.verify.Base
public import Spec.go_etcd_io.etcd.server.v3.verify.VerifyIfEnabled
public import Proof.go_etcd_io.etcd.server.v3.verify.MustVerifyIfEnabled
public import Proof.os.GetenvLinked
public import Proof.os.PkgInit
public import Proof.strings.ToLower

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.verify

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.verify.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

theorem IsVerificationEnabled.wp_proofStorageOff
    (henv : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERIFY" = go!"") :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.verify }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.verify.IsVerificationEnabled)) (Val #(go!"storage_wal")))
    {{ RET #false; True }} := by
  wp_start
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.go_etcd_io.etcd.client.pkg.v3.verify $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, #Hos, -⟩
  ihave #Htl := _root_.Perennial.os.testlog_of_isPkgInit $$ Hos
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  wp_apply os.Getenv.wp_linked $$ [$Htl]
  wp_apply strings.ToLower.wp_proof as %lv %Hlv
  have hl : lv = go!"" := (Hlv go!"" (by decide)).2 (by rw [henv]; decide)
  subst lv
  wp_auto
  wp_apply strings.ToLower.wp_proof as %av %Hav
  have ha : av = go!"storage_wal" := (Hav go!"storage_wal" (by decide)).2 (by decide)
  subst av
  iapply HΦ
  ipureintro; trivial

theorem VerifyIfEnabled.wp_proof (cfg : Config)
    (henv : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERIFY" = go!"") :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.verify }}
      (App (Val (@! VerifyIfEnabled)) (Val #cfg))
    {{ RET #GoInterface.nil; True }} := by
  wp_start
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.go_etcd_io.etcd.server.v3.verify $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, #Hverify, -⟩
  wp_auto
  wp_apply (IsVerificationEnabled.wp_proofStorageOff henv) $$ [$Hverify]
  iapply HΦ
  ipureintro; trivial

end Perennial.EtcdGrove.restore

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.verify.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

theorem srvverify.VerifyIfEnabled.wp_linkedUnset : srvverify.VerifyIfEnabled.specUnset (GF := GF) (hG := hG) := by
  intro cfg
  iintro %Φ ⟨#Hpkg, %Hoff⟩ HΦ
  unfold etcdVerifyUnset at Hoff
  iapply restore.VerifyIfEnabled.wp_proof cfg Hoff.get $$ Hpkg HΦ

theorem srvverify.MustVerifyIfEnabled.wp_linkedUnset : srvverify.MustVerifyIfEnabled.specUnset (GF := GF) (hG := hG) :=
  srvverify.MustVerifyIfEnabled.wp_proofUnset srvverify.VerifyIfEnabled.wp_linkedUnset

end Perennial.EtcdGrove
