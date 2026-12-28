/-
`storage.BackendQuota.Available`'s proof (`server/storage/quota.go:126-134`; #89 step 1, 2026-12-10):
the request's cost (`Cost`'s spec); at a nonzero cost, the backend's `Size` through the `Backend`
interface (`apply.quotaBackend`: the concrete `*backend`, `Size`'s spec over its metrics invariant)
and a wrapping `int64` comparison.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.BackendQuota__Available
public import Spec.go_etcd_io.etcd.server.v3.storage.BackendQuota__Cost
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem storage.BackendQuota.Available.wp_proof
    (hCost : storage.BackendQuota.Cost.spec (GF := GF) (hG := hG))
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG)) :
    storage.BackendQuota.Available.spec (GF := GF) (hG := hG) := by
  intro q be mx t r rm
  wp_start as ⟨#Hbe, #Hmx, #Hqb, #Hrm⟩
  try wp_auto
  wp_apply (hCost q t r rm) $$ [$Hrm] as %c %Hc
  try wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ; ipureintro; nofun
  iunfold apply.quotaBackend at Hqb
  icases Hqb with ⟨%b, %Hb, #Hm⟩
  subst Hb
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  try wp_auto
  wp_apply (hSize b) $$ [$Hbpkg $Hm] as %n -
  try wp_auto
  iapply HΦ; ipureintro
  intro _
  rcases Nat.eq_zero_or_pos rm.cost with h0 | h0
  · exfalso
    have hc0 := Hc (by unfold storage.QuotaReq.fits; omega)
    rw [h0] at hc0
    word
  · exact h0

end proof

end EtcdGrove
end Perennial
