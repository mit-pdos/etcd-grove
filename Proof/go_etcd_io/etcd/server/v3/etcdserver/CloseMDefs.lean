/- Lean-first (no Rocq counterpart).

**The error paths' `Close` at the backend's mode tag** (d4-hsc close, 2026-12-10; D5 of #92):
`bootstrappedStorage.Close.specTag`, the callee of `bootstrappedServer.Close.specTag` (`NewServerLentDefs.lean`) at the
tag `t`, and the plain specs as the tag-`none` instances of the tagged ones (`isStopChans` is `isStopChansM … none`),
so that the tagged proofs (`bootstrappedStorage__CloseM`, `bootstrappedServer__CloseM`) cover the plain ones too.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentDefs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedStorage__Close

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (D5) **`(*bootstrappedStorage).Close()` at the backend's mode tag `t`**: `bootstrappedStorage.Close.spec` with
the stop channels `isStopChansM … t` (its callee `bootstrappedBackend.Close.spec` is at any tag, since
`backend.backend.Close.spec` is mode-generic); `bootstrappedStorage.Close.spec` is `t = none`. -/
abbrev bootstrappedStorage.Close.specTag : Prop :=
  ∀ (s : Loc) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (be : Loc) (t : Option Fs.Ino),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      s ↦□ sto ∗ sto.backend' ↦□ bk ∗
      ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be⌝ ∗
      backend.isBackend γ P W Pk be Pr ∗ backend.isStopChansM γ P W Pk be t Pr ∗ backend.bOpen γ 1 }}
    (App (Val (s @!! go.GoType.PointerType bootstrappedStorage.ty @!! go!"Close")) (Val #()))
  {{ RET #(); True }}

/-- The plain `bootstrappedStorage.Close.spec` is the tagged one at `none`. -/
theorem bootstrappedStorage.Close.spec_of_specTag
    (h : bootstrappedStorage.Close.specTag (GF := GF) (hG := hG)) :
    bootstrappedStorage.Close.spec (GF := GF) (hG := hG) :=
  fun s sto bk γ P W Pk Pr be => h s sto bk γ P W Pk Pr be none

/-- The plain `bootstrappedServer.Close.spec` is the tagged one (`bootstrappedServer.Close.specTag`) at `none`. -/
theorem bootstrappedServer.Close.spec_of_specTag
    (h : bootstrappedServer.Close.specTag (GF := GF) (hG := hG)) :
    bootstrappedServer.Close.spec (GF := GF) (hG := hG) :=
  fun b bs sto bk γ P W Pk Pr be => h b bs sto bk γ P W Pk Pr be none

end spec

end EtcdGrove
end Perennial
