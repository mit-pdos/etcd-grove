/-
**An `rpctypes` error variable is `Error` of the map's entry** (#101 item 6, the old-password check, 2026-12-21):
`rpctypes.ErrX = Error(ErrGRPCX)` is the `EtcdError` with the code and the description of the entry `ErrGRPCX` of
`errStringToError`, so an error that `Error` maps through that entry IS the variable's value (what `errors.Is` compares).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.cache.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`err` is the value of every `rpctypes` variable of description `m`** (persistent): what `rpctypes.Error` makes of an
error of description `m`. -/
def etcdErrorVarLaw (err : GoInterface) (m : GoString) : IProp GF :=
  iprop(□ ∀ X : GoString, etcdErrorVarIs X m -∗ globalAddr X ↦□ err)

instance etcdErrorVarLaw_persistent (err : GoInterface) (m : GoString) :
    Persistent (etcdErrorVarLaw (GF := GF) err m) := by
  unfold etcdErrorVarLaw; infer_instance

/-- **The descriptions no `Authenticate` answers** (#101 item 6, error reasons, 2026-12-22): `ErrGRPCPermissionDenied`'s and
`ErrGRPCUserEmpty`'s, made only by the auth store's checks of a request's principal and by `UserAdd`
(`auth/store.go:430,876,894,906,926,938` at the pin `a6650bcb13a`), none of which `EtcdServer.Authenticate` reaches (`v3_server.go`: the
read index, `CheckPassword`, the prefix, the proposal, whose apply asks no permission). -/
def authnNeverDescs : List GoString := [permissionDeniedDesc, userEmptyDesc]

/-- **The descriptions with which a call's error is an attempt's, whatever the method** (#101 item 6, error reasons,
2026-12-22): no token refresh returns one (`getToken` maps `ErrAuthNotEnabled` to `nil`, and `Authenticate` answers neither
of the other two), so the caller's error outcome holds at them (`directOut`). -/
def directDescs : List GoString := authNotEnabledDesc :: authnNeverDescs

/-- **`err` can be a token refresh's error** (persistent): a non-nil `err` has a description that is none of `directDescs`. What
the client's `getToken` and `refreshToken` return. -/
def notRefreshDesc (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ -∗ ∃ d : GoString, descIs err d ∗ ⌜d ∉ directDescs⌝)

instance notRefreshDesc_persistent (err : GoInterface) : Persistent (notRefreshDesc (GF := GF) err) := by
  unfold notRefreshDesc; infer_instance

theorem notRefreshDesc_nil : ⊢ notRefreshDesc (GF := GF) GoInterface.nil := by
  unfold notRefreshDesc
  iintro %h
  exact absurd rfl h

/-- Two status codes of one error agree. -/
theorem statusCodeIs_agree (err : GoInterface) (c c' : w32) :
    statusCodeIs (GF := GF) err c ⊢ statusCodeIs err c' -∗ ⌜c = c'⌝ := by
  unfold statusCodeIs
  iintro (%h | %h | ⟨%e, %s, %m, %h, #H⟩) (%h' | %h' | ⟨%e', %s', %m', %h', #H'⟩)
  · ipureintro; rw [h.2, h'.2]
  · obtain ⟨e', h1, -⟩ := h'; rw [h.1] at h1; cases h1
  · rw [h.1] at h'; cases h'.1
  · obtain ⟨e, h1, -⟩ := h; rw [h'.1] at h1; cases h1
  · obtain ⟨e, -, -, h1⟩ := h; obtain ⟨e', -, -, h2⟩ := h'; ipureintro; rw [h1, h2]
  · obtain ⟨e0, h1, h2, -⟩ := h; rw [h1] at h'; obtain ⟨h3, h4⟩ := h'; cases h3; exact absurd h4 h2
  · rw [h'.1] at h; cases h.1
  · obtain ⟨e0, h1, h2, -⟩ := h'; rw [h1] at h; obtain ⟨h3, h4⟩ := h; cases h3; exact absurd h4 h2
  · obtain ⟨h1, -⟩ := h; obtain ⟨h2, -⟩ := h'; rw [h1] at h2; cases h2
    ihave %ha := EtcdGrove.status.grpcStatusIs_agree _ _ _ _ _ _ _ $$ H H'
    ipureintro; exact ha.2.1

/-- The `EtcdError` made of the map's entry at `x.desc'` is every variable's value of that description. -/
theorem etcdErrorVarLaw_of (x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError) (mref : Loc)
    (M : GMap GoString GoInterface) (v : GoInterface) (hv : M !! x.desc' = some v) :
    (globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.errStringToError ↦□ mref : IProp GF) ∗ mref ↦$□ M ∗
      statusCodeIs v x.code' ⊢
      etcdErrorVarLaw (interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x) x.desc' := by
  iintro ⟨#Hg, #HM, #Hc⟩
  unfold etcdErrorVarLaw etcdErrorVarIs
  iintro !> %X ⟨%y, %mref', %M', %v', #HX, %Hy, #Hg', #HM', %Hv', #Hc'⟩
  icombine Hg Hg' gives %h1
  subst h1
  ihave %h2 := ownMap_agree mref _ _ M M' $$ [HM HM']
  · iframe #
  subst h2
  rw [hv] at Hv'
  cases Hv'
  ihave %h3 := statusCodeIs_agree _ _ _ $$ Hc Hc'
  have : x = y := by cases x; cases y; simp_all
  subst this
  iexact HX

/-- An error whose description is not a key of the map is no variable's. -/
theorem etcdErrorVarLaw_none (err : GoInterface) (m : GoString) (mref : Loc)
    (M : GMap GoString GoInterface) (hv : M !! m = none) :
    (globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.errStringToError ↦□ mref : IProp GF) ∗ mref ↦$□ M ⊢
      etcdErrorVarLaw err m := by
  iintro ⟨#Hg, #HM⟩
  unfold etcdErrorVarLaw etcdErrorVarIs
  iintro !> %X ⟨%y, %mref', %M', %v', -, -, #Hg', #HM', %Hv', -⟩
  icombine Hg Hg' gives %h1
  subst h1
  ihave %h2 := ownMap_agree mref _ _ M M' $$ [HM HM']
  · iframe #
  subst h2
  rw [hv] at Hv'
  cases Hv'

/-- **`rpctypes.ErrAuthNotEnabled` is `Error` of its entry** (`Error(ErrGRPCAuthNotEnabled)`), from the package's fact. -/
theorem errAuthNotEnabledIs_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      etcdErrorVarIs go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrAuthNotEnabled authNotEnabledDesc := by
  iintro #Hp
  ihave Hi : (rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hx, -⟩
  iexact Hx

/-- **`rpctypes.ErrPermissionDenied` is an `EtcdError` of its description**, from the package's fact. -/
theorem errPermissionDenied_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      ∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError,
        globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrPermissionDenied ↦□
          interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x ∗ ⌜x.desc' = permissionDeniedDesc⌝ := by
  iintro #Hp
  ihave Hi : (rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%x, #Hx, %Hd⟩, -⟩
  iexists x
  iframe Hx
  ipureintro; exact Hd

/-- **`rpctypes.ErrNoSpace` is an `EtcdError` of its description**, from the package's fact. -/
theorem errNoSpace_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      ∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError,
        globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrNoSpace ↦□
          interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x ∗ ⌜x.desc' = noSpaceDesc⌝ := by
  iintro #Hp
  ihave Hi : (rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%x, #Hx, %Hd⟩⟩
  iexists x
  iframe Hx
  ipureintro; exact Hd

/-- **`rpctypes.ErrUserEmpty` is an `EtcdError` of its description**, from the package's fact. -/
theorem errUserEmpty_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      ∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError,
        globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrUserEmpty ↦□
          interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x ∗ ⌜x.desc' = userEmptyDesc⌝ := by
  iintro #Hp
  ihave Hi : (rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, -, -, -, ⟨%x, #Hx, %Hd⟩, -⟩
  iexists x
  iframe Hx
  ipureintro; exact Hd

end defs

end EtcdGrove
end Perennial
