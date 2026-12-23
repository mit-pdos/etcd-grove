/-
**A stored user as its protobuf codec's objects** (#91 landing B2, 2026-12-23): what `proto.MarshalUser` and
`proto.UnmarshalUser` need between the auth store's predicates (`ownUser`, `ownUserX`, `Buckets.lean`) and the codec's
(`EtcdPb.authUserOwnP`, `EtcdPb.authUserDecC`, `authpb/PbUser.lean`):

- `ownUser_ownP`: an `ownUser` is an owned message holding `userC` of its record through some references, and that
  message back, at the same references and any size cache, is the `ownUser` (its slices and `Options` are read-only);
- `authUserDecC_X`: the message decoded from the record's encoding is an `ownUserX`;
- `userC_strOk`, `userC_ufValid`: a record whose roles are valid UTF-8 marshals, its unknown fields valid.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Buckets
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUser
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrMarshalC

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

theorem userC_strOk (x : UserRec) (h : ∀ r ∈ x.roles, utf8Valid r) : authUserStrOk (userC x) :=
  fun r hr => (apply.utf8Valid_iff_pbcodec r).1 (h r hr)

theorem userC_optsValid (x : UserRec) (o : UserAddOptsC) (h : (userC x).options = some o) :
    ufWire userAddOptsSchema o.uf := by
  simp only [userC, Option.map_eq_some_iff] at h
  obtain ⟨u, hu, rfl⟩ := h
  exact x.optsOk u hu

theorem userC_ufValid (x : UserRec) : authUserUfValid (userC x) :=
  ⟨ufWire_nil _, userC_optsValid x⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A user's frozen `Options` is the codec's frozen sub-message. -/
theorem userOptsIs_optUao (o : Loc) (b : Bool) (ou : Option GoString) (hu : userOptsUfOk ou) :
    userOptsIs (GF := GF) o b ou ⊢ optUao o (ou.map fun u => ⟨b, u⟩) := by
  unfold userOptsIs
  iintro (%H | ⟨%Hn, %uf, %u, %He, #Hb, #Huf, #Hu, %γ, #Hi⟩)
  · obtain ⟨h1, -, rfl⟩ := H
    simp only [Option.map_none, optUao]
    ipureintro; exact h1
  subst He
  simp only [Option.map_some, optUao]
  unfold userAddOptsRoC userAddOptsCells userAddOptsFields pbMsg
  isplitr
  · ipureintro; exact Hn
  isplitr
  · iexact Hb
  isplitr
  · isplitr
    · iexists γ; unfold pbCacheInv; iexact Hi
    isplitr
    · iexists uf; iframe Huf Hu
    ipureintro
    show ufWire (pbSchemaOf authpb.UserAddOptions.ty) u
    rw [pbSchemaOf_userAddOpts]
    exact ufWire_nilSchema (hu u rfl)
  ipureintro; exact hu u rfl

/-- **An owned user is an owned message holding its content**, and that message back, at any size cache, is the
owned user. -/
theorem ownUser_ownP (p : Loc) (x : UserRec) :
    ownUser (GF := GF) p x ⊢ ∃ (r : AuthUserRefs) (sc : w32), authUserOwnP p (userC x) r sc ∗
      ∀ sc' : w32, authUserOwnP p (userC x) r sc' -∗ ownUser p x := by
  unfold ownUser authUserOwnP authUserData userC
  iintro ⟨%st, %name, %pw, %roles, %o, %sc, Hp, #Hn, #Hw, #Hr, #Ho⟩
  iexists ⟨name, pw, roles, o, slice.nil⟩, sc
  simp only
  isplitl [Hp]
  · iexists st
    iframe Hp
    isplitr
    · isplitr
      · iexists DFrac.discard; iexact Hn
      isplitr
      · iexists DFrac.discard; iexact Hw
      isplitr
      · iexists DFrac.discard; iexact Hr
      isplitr
      · iapply (userOptsIs_optUao o x.noPassword x.optsUF x.optsOk); iexact Ho
      iexists DFrac.discard
      iapply ownSlice_nil
    ipureintro; exact ufWire_nil _
  iintro %sc' ⟨%st', Hp, -⟩
  iexists st', name, pw, roles, o, sc'
  iframe Hp Hn Hw Hr Ho

/-- **The message decoded from a user's encoding is that user, owned.** -/
theorem authUserDecC_X (E : CoPset) (p : Loc) (x : UserRec) :
    authUserDecC (GF := GF) p (userC x) ⊢ |={E}=> ownUserX p x := by
  unfold authUserDecC authUserDecSt ownUserX userC
  iintro ⟨⟨%v, Hp, HN, HW, HR, HRc, Ho, -, -, %Hz⟩, -⟩
  rcases v with ⟨st, nm, pw, rs, o, uf, sc⟩
  replace Hz := Hz rfl
  simp only at Hz ⊢
  subst Hz
  imod ownSlice_persist _ _ _ $$ HN with #HN
  imod ownSlice_persist _ _ _ $$ HW with #HW
  ihave Ho : |={E}=> userOptsX (GF := GF) o x.noPassword x.optsUF $$ [Ho]
  · have hnp := x.npOk
    unfold userOptsX
    cases ho : x.optsUF with
    | none =>
      have hb : x.noPassword = false := by
        cases hb : x.noPassword with
        | false => rfl
        | true => exact absurd ho (hnp hb)
      simp only [Option.map_none, optUaoDec]
      icases Ho with %Ho
      imodintro
      ileft
      ipureintro; exact ⟨Ho, hb, trivial⟩
    | some u =>
      simp only [Option.map_some, optUaoDec]
      unfold userAddOptsDecSt
      icases Ho with ⟨%w, Hw, %Hb, Hu, -⟩
      rcases w with ⟨st', b', us, sc'⟩
      simp only at Hb ⊢
      subst Hb
      imod ownSlice_persist _ _ _ $$ Hu with #Hu
      imodintro
      iright
      iexists st', us, u, sc'
      iframe Hw Hu
      ipureintro; rfl
  imod Ho with Ho
  imodintro
  iexists st, nm, pw, rs, o, sc
  iframe Hp HN HW HR HRc Ho

end defs

end auth
end EtcdGrove
end Perennial
