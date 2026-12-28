/-
The environment in which etcd's storage check does not run (`server/verify/verify.go`). (p2-su-close, 2026-12-25) Lean-first.

`EtcdVerifyOff` (`Proof/go_etcd_io/etcd/client/pkg/v3/verify/Env.lean`) says that the values `all`, `assert` and `lock` are not set. The check of the storage has its own value,
`storage_wal`, which that predicate allows.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Env

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **`ETCD_VERIFY` is unset, or empty, in this process**, so no check of etcd's runs, the storage's included. A fact of the environment, as `EtcdVerifyOff`, which it
implies; stated for every registration of the Linux extension. -/
def etcdVerifyUnset {GF : Iris.BundledGFunctors} {hlc : Iris.HasLC} [GooseExts] [GooseSemantics] [GooseInterp]
    [hG : HeapGS hlc GF] : Prop :=
  Fs.EnvAll (L := hG.goose_localGS) (fun e => e go!"ETCD_VERIFY" = go!"")

theorem etcdVerifyUnset_of_env {GF : Iris.BundledGFunctors} {hlc : Iris.HasLC} [GooseExts] [GooseSemantics]
    [GooseInterp] [ExtSemantics Fs.fsExt] [HasExt Fs.fsExt] [hG : HeapGS hlc GF]
    (h : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERIFY" = go!"") :
    etcdVerifyUnset (GF := GF) (hG := hG) := by
  unfold etcdVerifyUnset; exact Fs.envAll_of h

end EtcdGrove
end Perennial
