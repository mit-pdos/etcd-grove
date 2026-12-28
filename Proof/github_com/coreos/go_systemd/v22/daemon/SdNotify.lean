/-
The proof of `daemon.SdNotify`'s early return (`Spec/github_com/coreos/go_systemd/v22/daemon/SdNotify.lean`): with `NOTIFY_SOCKET` unset,
`socketAddr.Name` is empty and it returns `(false, nil)` before it dials. (p2-serveclients, 2026-12-28) Lean-first, no Rocq counterpart.
-/
module

public import Spec.github_com.coreos.go_systemd.v22.daemon.SdNotify
public import Spec.os.Getenv
public import Perennial.Proof.ProofPrelude

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.github_com.coreos.go_systemd.v22.daemon.Assumptions]

theorem daemon.SdNotify.wp_proof (wp_Getenv : os.Getenv.spec (GF := GF) (hG := hG)) :
    daemon.SdNotify.spec (GF := GF) (hG := hG) := by
  intro u state henv
  wp_start
  wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_Getenv go!"NOTIFY_SOCKET"
  rw [henv]
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
