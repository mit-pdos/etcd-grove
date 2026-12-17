/- Linear authorization of the internal simple token at index zero. -/
module
public import Proof.go_etcd_io.etcd.server.v3.auth.PrefixModel

@[expose] public section
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace auth
open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext] {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

def rootIssuer (g γp : GName) : IProp GF :=
  iprop(□ ∀ pre : GoString, prefix.fresh γp pre -∗ |={⊤}=>
    ghostMapElem g (simpleTok pre (W64 0)) (DFrac.own 1) go!"root")

instance (g γp : GName) : Persistent (rootIssuer (GF := GF) g γp) := by
  unfold rootIssuer; infer_instance

end auth
end EtcdGrove
end Perennial
