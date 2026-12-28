/-
**`AuthUserAddRequest`'s grpc request model as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04;
the template `wrapperspb/StringValueCodec.lean`, the owned `recv` of `AuthMsgCodec.lean`'s
`AuthenticateRequest`; survey row 23, blockers A/B/H): `pbAuthUserAddRequest` (`InvAuthConn.lean`) restated
over its instance (`etcdserverpb/PbAuthUserAddRequest.lean`, its `Options` the `authpb.UserAddOptions`
instance `authpb/PbUserAddOptions.lean`), with the bridge `CodecAtE`, read through
`authUserAddReqToM` (the name and the password).

- `send`: an owned message (the instance's `ownC`, whose `Options` is a frozen `UserAddOptions` or nil), with
  no unknown fields at either level, `HashedPassword` empty and `NoPassword` false (the old `send`'s
  `HashedPassword = []` and `userOptsFalse`); no UTF-8 conjunct (question B (ii)).
- `recv`/`recvOwn`: the old `recvOwn` holds the `Password` and `HashedPassword` fields owned (the server
  writes them), which a frozen message cannot give: as `AuthenticateRequest`'s, `recv` is only `⌜l ≠ null⌝`
  and `recvOwn` the instance's `ownC`, with `HashedPassword` empty and `NoPassword` false. No freeze law is
  used.

**The new `recv` and `recvOwn` give the old ones** (`authUserAddReq_recvU_recv`, after an update, 2026-12-23):
`auth.userOptsIs` keeps the options' hidden cells in protobuf's runtime invariant, as the instance's frozen
`UserAddOptions` (`userAddOptsRoC`) does; until then its size cache was in an invariant of its own, which no frozen
message gives. The producer's route is `authUserAddReqSendU_of_lit`: the instance's intro law on the client's
literal, its `Options` an owned `UserAddOptions` frozen by that type's freeze law.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn
public import Proof.go_etcd_io.etcd.server.v3.auth.RequestsIntro
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddRequest
public import Proof.google_golang_org.protobuf.proto.WireSize

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-! ## The model read off the content, and the wire's encodings (heap-free) -/

/-- **A `*pb.AuthUserAddRequest`'s model, read off its content**: the user's name and password. -/
def authUserAddReqToM (c : AuthUserAddReqC) : UserAddW := ⟨c.name, c.password⟩

/-- **The content facts the old model pins**: `HashedPassword` empty, `NoPassword` false (or no `Options`). -/
def userAddReqOk (c : AuthUserAddReqC) : Prop :=
  c.hashedPassword = [] ∧ ∀ o, c.options = some o → o.noPassword = false

/-- **The encodings of a user addition** (heap-free): `authUserAddReqEnc` of a content whose model is `m`,
whose strings are valid UTF-8 (it marshals), with no unknown fields at either level, `HashedPassword` empty
and `NoPassword` false, and its strings' bound below grpc's. -/
def authUserAddReqEncU : UserAddW → List w8 → Prop :=
  wireEncRel authUserAddReqToM
    (fun c => authUserAddReqStrOk c ∧ authUserAddReqUfValid c ∧ c.uf = [] ∧ userAddReqOk c ∧
      (∀ o, c.options = some o → o.uf = []) ∧ c.name.length + c.password.length + wireSlack < grpcMsgMax)
    authUserAddReqEnc

theorem userAdd_lenSize_le (bs : List w8) (h : bs.length < 2 ^ 64) : EtcdPb.lenSize bs ≤ bs.length + 11 := by
  have hv := varintSize_le_of_lt128 9 bs.length (Nat.lt_of_lt_of_le h (by decide))
  unfold EtcdPb.lenSize
  split <;> omega

/-- A request with no unknown fields at either level and no hashed password is within the old model's
`wireLen`. -/
theorem authUserAddReqSize_le (c : AuthUserAddReqC) (hu : c.uf = []) (hh : c.hashedPassword = [])
    (hou : ∀ o, c.options = some o → o.uf = [])
    (hw : (authUserAddReqToM c).name.length + (authUserAddReqToM c).pw.length + wireSlack < grpcMsgMax) :
    authUserAddReqSize c ≤ (authUserAddReqToM c).name.length + (authUserAddReqToM c).pw.length + wireSlack := by
  simp only [authUserAddReqToM] at hw ⊢
  unfold grpcMsgMax wireSlack at *
  have h1 := userAdd_lenSize_le c.name (by omega)
  have h2 := userAdd_lenSize_le c.password (by omega)
  have h3 : optLenSize (c.options.map userAddOptsSize) ≤ 4 := by
    cases ho : c.options with
    | none => simp only [Option.map_none, optLenSize]; omega
    | some o =>
      have hs : userAddOptsSize o ≤ 2 := by
        unfold userAddOptsSize; rw [hou o ho]; simp only [List.length_nil]; split <;> omega
      have hv := varintSize_le_of_lt128 0 (userAddOptsSize o) (by omega)
      simp only [Option.map_some, optLenSize]; omega
  have h0 : EtcdPb.lenSize ([] : List w8) = 0 := by simp [EtcdPb.lenSize]
  unfold authUserAddReqSize
  rw [hu, hh, h0]
  simp only [List.length_nil]
  omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem pbAuthUserAddReqO_ownC_eq : (pbAuthUserAddReqO (GF := GF)).ownC = authUserAddReqOwnC := rfl

theorem pbHeld_authUserAddReq_own (l : Loc) (c : AuthUserAddReqC) :
    pbHeld (pbAuthUserAddReqC (GF := GF)) pbAuthUserAddReqO PbHold.own l c = authUserAddReqOwnC l c := rfl

open Iris.ProofMode in
theorem authUserAddReqOwnC_nn (l : Loc) (c : AuthUserAddReqC) :
    authUserAddReqOwnC (GF := GF) l c ⊢ authUserAddReqOwnC l c ∗ ⌜l ≠ null⌝ := by
  unfold authUserAddReqOwnC authUserAddReqOwnP
  iintro ⟨%sc, %po, %v, Hl, Hr⟩
  ihave %Hnn := typedPointsto_not_null $$ Hl
  isplitl
  · iexists sc, po, v
    isplitl [Hl]
    · iexact Hl
    · iexact Hr
  · ipureintro; exact Hnn

/-- **A sender's `*pb.AuthUserAddRequest` holding `m`** (restated): owned, no unknown fields at either level,
`HashedPassword` empty and `NoPassword` false, its strings' bound below grpc's. -/
def authUserAddReqSendU (l : Loc) (m : UserAddW) : IProp GF :=
  iprop(∃ c : AuthUserAddReqC, (pbAuthUserAddReqO (GF := GF)).ownC l c ∗
    ⌜authUserAddReqToM c = m ∧ c.uf = [] ∧ userAddReqOk c ∧ (∀ o, c.options = some o → o.uf = []) ∧
      c.name.length + c.password.length + wireSlack < grpcMsgMax⌝)

/-- **A received `*pb.AuthUserAddRequest`** (restated): not `null`; the message itself is `recvOwn`'s. -/
def authUserAddReqRecvU (l : Loc) (_ : UserAddW) : IProp GF := iprop(⌜l ≠ null⌝)

/-- **What the receiver owns of a received `*pb.AuthUserAddRequest` holding `m`** (restated): the whole
message, owned (the server writes its `Password` and `HashedPassword`), `HashedPassword` empty and
`NoPassword` false, no unknown fields at its level, its encoding below grpc's. -/
def authUserAddReqRecvOwnU (l : Loc) (m : UserAddW) : IProp GF :=
  iprop(∃ c : AuthUserAddReqC, (pbAuthUserAddReqO (GF := GF)).ownC l c ∗
    ⌜authUserAddReqToM c = m ∧ userAddReqOk c ∧ c.uf = [] ∧ authUserAddReqSize c < grpcMsgMax⌝)

/-- **`pbAuthUserAddRequest` restated over the instance.** -/
def pbAuthUserAddRequestU : ProtoMsg GF :=
  { pbAuthUserAddRequest with enc := some authUserAddReqEncU, send := authUserAddReqSendU, recv := authUserAddReqRecvU,
                              recv_persistent := fun _ _ => by unfold authUserAddReqRecvU; infer_instance,
                              recvOwn := authUserAddReqRecvOwnU }

theorem pbAuthUserAddRequestU_send : (pbAuthUserAddRequestU (GF := GF)).send = authUserAddReqSendU := rfl

/-- **`authpb.UserAddOptions`'s freeze law** (#37's, to come): the client's owned options literal frozen
before it is put in the request. -/
abbrev userAddOptsFreezeLaw : Prop :=
  ∀ (l : Loc) (c : UserAddOptsC),
    (pbUserAddOptsO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbUserAddOptsC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The producer's route to the restated `send`** (the old `send` does not give it: see the header): the
client's literal, `HashedPassword` empty, its `Options` an owned `UserAddOptions` with `NoPassword` false and
no unknown fields, frozen by that type's freeze law, and the request's intro law. -/
theorem authUserAddReqSendU_of_lit (hof : userAddOptsFreezeLaw (GF := GF)) (l : Loc)
    (v : etcdserverpb.AuthUserAddRequest) (o : UserAddOptsC) (du : DFrac)
    (hh : v.HashedPassword' = []) (hn : o.noPassword = false) (hou : o.uf = [])
    (hw : v.Name'.length + v.Password'.length + wireSlack < grpcMsgMax) :
    l ↦ v ∗ (pbUserAddOptsO (GF := GF)).ownC v.Options' o ∗ v.unknownFields' ↦*{du} ([] : List w8) ⊢
      |={⊤}=> authUserAddReqSendU (GF := GF) l ⟨v.Name', v.Password'⟩ := by
  have hf : (pbUserAddOptsO (GF := GF)).ownC v.Options' o ⊢ |={⊤}=> optUao (GF := GF) v.Options' (some o) :=
    hof _ _
  have hi := authUserAddReqOwnC_intro (GF := GF) l v (some o) du [] (ufWire_nil _)
  iintro ⟨Hl, Ho, Hu⟩
  imod hf $$ Ho with Ho
  ihave Hc := hi $$ [Hl Ho Hu]
  · iframe
  imodintro
  unfold authUserAddReqSendU
  simp only [pbAuthUserAddReqO_ownC_eq]
  iexists (⟨v.Name', v.Password', some o, v.HashedPassword', []⟩ : AuthUserAddReqC)
  iframe Hc
  ipureintro
  refine ⟨rfl, rfl, ⟨hh, fun o' ho' => ?_⟩, fun o' ho' => ?_, hw⟩
  · simp only [Option.some.injEq] at ho'; rw [← ho']; exact hn
  · simp only [Option.some.injEq] at ho'; rw [← ho']; exact hou

open Iris.ProofMode in
/-- **The restated `pbAuthUserAddRequest` is protobuf's codec at `pbAuthUserAddReqC`** (closed: its received
message is owned). -/
theorem pbAuthUserAddRequestU_codecAt :
    (pbAuthUserAddRequestU (GF := GF)).CodecAtE authUserAddReqEncU pbAuthUserAddReqC pbAuthUserAddReqO
      authUserAddReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hok, huf, -⟩, rfl⟩
    exact ⟨c, rfl, hok, (pbAuthUserAddReqC_ufValid c).2 huf, rfl⟩
  · -- the sender's message: owned, comes back
    intro l m
    rw [pbAuthUserAddRequestU_send]
    unfold authUserAddReqSendU
    simp only [pbAuthUserAddReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf, hok, hou, hb⟩ := Hv
    have hval : authUserAddReqUfValid c := by
      refine ⟨by rw [huf]; exact ufWire_nil _, fun o ho => ?_⟩
      rw [hou o ho]; exact ufWire_nil _
    iexists PbHold.own, c
    rw [pbHeld_authUserAddReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨c, rfl, ⟨hm, hval, huf, hok, hou, hb⟩, rfl⟩,
        fun hw => authUserAddReqSize_le c huf hok.1 hou hw⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf, hok, hou, hb⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.AuthUserAddRequest)) ⊢ authUserAddReqAny l
    unfold authUserAddReqAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, the receiver's
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨h8', hu', huf, hok', hou, hb⟩, heq⟩ := henc
    have hcc : c' = c := huniq c' h8' ((pbAuthUserAddReqC_ufValid c').2 hu') heq.symm
    subst hcc
    change authUserAddReqOwnC l c' ⊢
      |={⊤}=> authUserAddReqRecvU l (authUserAddReqToM c') ∗ authUserAddReqRecvOwnU l (authUserAddReqToM c')
    iintro H
    icases authUserAddReqOwnC_nn l c' $$ H with ⟨H, %Hnn⟩
    imodintro
    unfold authUserAddReqRecvU authUserAddReqRecvOwnU
    simp only [pbAuthUserAddReqO_ownC_eq]
    isplitr
    · ipureintro; exact Hnn
    · iexists c'
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, hok', huf, Nat.lt_of_le_of_lt (authUserAddReqSize_le c' huf hok'.1 hou hb) hb⟩

open Iris.ProofMode in
/-- **The restated `recv` and `recvOwn` give the old ones** (after an update: the `Name`, `Options` and
unknown-field cells persisted; since 2026-12-23: `auth.userOptsIs`'s hidden cells are in protobuf's
invariant). -/
theorem authUserAddReq_recvU_recv (l : Loc) (m : UserAddW) :
    authUserAddReqRecvU (GF := GF) l m ∗ authUserAddReqRecvOwnU l m ⊢
      |={⊤}=> (pbAuthUserAddRequest (GF := GF)).recv l m ∗ (pbAuthUserAddRequest (GF := GF)).recvOwn l m := by
  simp only [pbAuthUserAddRequest]
  unfold authUserAddReqRecvU authUserAddReqRecvOwnU
  simp only [pbAuthUserAddReqO_ownC_eq]
  unfold authUserAddReqOwnC authUserAddReqOwnP
  iintro ⟨%Hnn, %c, ⟨%sc, %po, %v, Hl, %Hv, #Ho, ⟨%du, Hus⟩⟩, %Hm⟩
  obtain ⟨h1, h2, h3, h4, -, -⟩ := Hv
  obtain ⟨rfl, ⟨hh, hn⟩, -, -⟩ := Hm
  rcases v with ⟨st, n, p, o, hp, us, sc'⟩
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  iStructNamed Hl
  ipersist Name
  ipersist Options
  ipersist unknownFields
  imod ownSlice_persist _ _ _ $$ Hus with #Hus
  imodintro
  simp only [authUserAddReqToM]
  rw [hh]
  iframe Name Password HashedPassword
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists c.uf
    unfold EtcdPb.pbUfRo
    iexists us
    iframe unknownFields Hus
  iexists o
  iframe Options
  unfold userOptsFalse
  rcases hc : c.options with _ | x
  · simp only [optUao]
    icases Ho with %Ho
    iapply auth.userOptsAt_intro
    iexists none
    isplitr
    · ipureintro; exact auth.userOptsUfOk_none
    iapply auth.userOptsIs_intro
    ileft; ipureintro; exact ⟨Ho, rfl, rfl⟩
  · simp only [optUao]
    rw [← hn x hc]
    iapply auth.userOptsAt_of_roC o x $$ Ho

end defs

end EtcdGrove
end Perennial
