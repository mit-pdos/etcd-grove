/-
**`AuthRoleGrantPermissionRequest`'s grpc request model as protobuf's codec** (#81 K-a2, step S6 preparation,
2026-12-04; the template `wrapperspb/StringValueCodec.lean`; survey row 26, blockers A/B/H):
`pbAuthRoleGrantPermissionRequest` (`InvAuthConn.lean`) restated over its instance
(`etcdserverpb/PbAuthRoleGrantPermissionRequest.lean`, its `Perm` the `authpb.Permission` instance
`authpb/PbPermission.lean`), with the bridge `CodecAtE`, read through `authRoleGrantPermissionReqToM` (the
name and the permission's type, key and range end).

- `send`: an owned message (the instance's `ownC`, whose `Perm` is a frozen `Permission`, `permRoC`), with a
  `Perm`, no unknown fields at either level, the key below `2 ^ 63 - 1` (the old `ownPermW`'s bound); no
  UTF-8 conjunct (question B (ii)).
- `recv`: frozen (the instance's `roC`), with a `Perm` whose key is below `2 ^ 63 - 1`; the decoded message
  is frozen by the request's freeze law (a hypothesis, `authRoleGrantPermissionReqFreezeLaw`, #37's to come).

**The new `recv` gives the old one** (`authRoleGrantPermissionReq_recvU_recv`, 2026-12-23): `auth.ownPermW` keeps the
permission's hidden cells in protobuf's runtime invariant, as the instance's frozen `Permission` (`permRoC`) does;
until then its size cache was in an invariant of its own, which no frozen message gives. The producer's route is
`authRoleGrantPermissionReqSendU_of_lit`: the instance's intro law on the client's literal, its `Perm` an owned
`Permission` frozen by `Permission`'s freeze law.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn
public import Proof.go_etcd_io.etcd.server.v3.auth.RequestsIntro
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionRequest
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

/-- **A permission's wire model, read off an optional `Permission` content** (the empty permission's if
absent; the restated messages say it is present). -/
def grPermWOf (o : Option PermC) : auth.PermW :=
  ⟨(o.getD permEmpty).permType, (o.getD permEmpty).key, (o.getD permEmpty).rangeEnd⟩

/-- **A `*pb.AuthRoleGrantPermissionRequest`'s model, read off its content**: the role's name and the
permission. -/
def authRoleGrantPermissionReqToM (c : AuthRoleGrantPermissionReqC) : GoString × auth.PermW :=
  (c.name, grPermWOf c.perm)

/-- **The content facts the restated `recv` promises**: a `Perm`, its key below `2 ^ 63 - 1` (the old
`ownPermW`'s bound: protobuf-go appends a byte to it). -/
def grPermReqOk (c : AuthRoleGrantPermissionReqC) : Prop :=
  ∃ p, c.perm = some p ∧ p.key.length < 2 ^ 63 - 1

/-- **Its strings' bound is below grpc's** (the model's `wireLen`, which `Invoke` asks). -/
def grPermReqBound (c : AuthRoleGrantPermissionReqC) : Prop :=
  (authRoleGrantPermissionReqToM c).1.length + (authRoleGrantPermissionReqToM c).2.key.length +
    (authRoleGrantPermissionReqToM c).2.rangeEnd.length + wireSlack < grpcMsgMax

/-- **The encodings of a permission grant to a role** (heap-free): `authRoleGrantPermissionReqEnc` of a
content whose model is `m`, whose name is valid UTF-8 (it marshals), with no unknown fields at either level
and a `Perm` (`grPermReqOk`), its strings' bound below grpc's (`grPermReqBound`). -/
def authRoleGrantPermissionReqEncU : GoString × auth.PermW → List w8 → Prop :=
  wireEncRel authRoleGrantPermissionReqToM
    (fun c => authRoleGrantPermissionReqStrOk c ∧ authRoleGrantPermissionReqUfValid c ∧ c.uf = [] ∧
      grPermReqOk c ∧ (∀ p, c.perm = some p → p.uf = []) ∧ grPermReqBound c)
    authRoleGrantPermissionReqEnc

theorem grPerm_lenSize_le (bs : List w8) (h : bs.length < 2 ^ 64) : EtcdPb.lenSize bs ≤ bs.length + 11 := by
  have hv := perm_varintSize_lt_two_pow_64 bs.length h
  unfold EtcdPb.lenSize
  split <;> omega

theorem grPerm_varSize_le (x : w64) : varSize x ≤ 11 := by
  unfold varSize
  split
  · omega
  · have hx : uint.nat x < 2 ^ 64 := by word
    have := perm_varintSize_lt_two_pow_64 (uint.nat x) hx
    omega

/-- A request with a `Perm` and no unknown fields is within the old model's `wireLen`. -/
theorem authRoleGrantPermissionReqSize_le (c : AuthRoleGrantPermissionReqC) (p : PermC)
    (hp : c.perm = some p) (hu : c.uf = []) (hpu : p.uf = [])
    (hw : (authRoleGrantPermissionReqToM c).1.length + (authRoleGrantPermissionReqToM c).2.key.length +
      (authRoleGrantPermissionReqToM c).2.rangeEnd.length + wireSlack < grpcMsgMax) :
    authRoleGrantPermissionReqSize c ≤
      (authRoleGrantPermissionReqToM c).1.length + (authRoleGrantPermissionReqToM c).2.key.length +
      (authRoleGrantPermissionReqToM c).2.rangeEnd.length + wireSlack := by
  simp only [authRoleGrantPermissionReqToM, grPermWOf, hp, Option.getD_some] at hw ⊢
  unfold grpcMsgMax wireSlack at *
  have h1 := grPerm_lenSize_le c.name (by omega)
  have h2 := grPerm_lenSize_le p.key (by omega)
  have h3 := grPerm_lenSize_le p.rangeEnd (by omega)
  have h4 := grPerm_varSize_le (W64 (sint.Z p.permType))
  have hps : permSize p ≤ p.key.length + p.rangeEnd.length + 33 := by
    unfold permSize; rw [hpu]; simp only [List.length_nil]; omega
  have h5 := perm_varintSize_lt_two_pow_64 (permSize p) (by omega)
  unfold authRoleGrantPermissionReqSize
  rw [hp, hu]
  simp only [Option.map_some, optLenSize, List.length_nil]
  omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem pbAuthRoleGrantPermissionReqO_ownC_eq :
    (pbAuthRoleGrantPermissionReqO (GF := GF)).ownC = authRoleGrantPermissionReqOwnC := rfl

theorem pbHeld_authRoleGrantPermissionReq_own (l : Loc) (c : AuthRoleGrantPermissionReqC) :
    pbHeld (pbAuthRoleGrantPermissionReqC (GF := GF)) pbAuthRoleGrantPermissionReqO PbHold.own l c =
      authRoleGrantPermissionReqOwnC l c := rfl

/-- **A sender's `*pb.AuthRoleGrantPermissionRequest` holding `m`** (restated): owned, with a `Perm`, no
unknown fields at either level, its strings' bound below grpc's. -/
def authRoleGrantPermissionReqSendU (l : Loc) (m : GoString × auth.PermW) : IProp GF :=
  iprop(∃ c : AuthRoleGrantPermissionReqC, (pbAuthRoleGrantPermissionReqO (GF := GF)).ownC l c ∗
    ⌜authRoleGrantPermissionReqToM c = m ∧ c.uf = [] ∧ grPermReqOk c ∧ (∀ p, c.perm = some p → p.uf = []) ∧
      grPermReqBound c⌝)

/-- **A received `*pb.AuthRoleGrantPermissionRequest` holding `m`** (restated): frozen, with a `Perm`, no
unknown fields at its level, its encoding below grpc's. -/
def authRoleGrantPermissionReqRecvU (l : Loc) (m : GoString × auth.PermW) : IProp GF :=
  iprop(∃ c : AuthRoleGrantPermissionReqC, (pbAuthRoleGrantPermissionReqC (GF := GF)).data.roC l c ∗
    ⌜authRoleGrantPermissionReqToM c = m ∧ grPermReqOk c ∧ c.uf = [] ∧
      authRoleGrantPermissionReqSize c < grpcMsgMax⌝)

instance authRoleGrantPermissionReqRecvU_persistent (l : Loc) (m : GoString × auth.PermW) :
    Persistent (authRoleGrantPermissionReqRecvU (GF := GF) l m) := by
  unfold authRoleGrantPermissionReqRecvU; simp only [pbAuthRoleGrantPermissionReqC_roC]; infer_instance

/-- **`pbAuthRoleGrantPermissionRequest` restated over the instance.** -/
def pbAuthRoleGrantPermissionRequestU : ProtoMsg GF :=
  { pbAuthRoleGrantPermissionRequest with
    send := authRoleGrantPermissionReqSendU, recv := authRoleGrantPermissionReqRecvU,
    recv_persistent := fun l m => authRoleGrantPermissionReqRecvU_persistent l m }

theorem pbAuthRoleGrantPermissionRequestU_send :
    (pbAuthRoleGrantPermissionRequestU (GF := GF)).send = authRoleGrantPermissionReqSendU := rfl

/-- **`AuthRoleGrantPermissionRequest`'s freeze law** (#37's, to come). -/
abbrev authRoleGrantPermissionReqFreezeLaw : Prop :=
  ∀ (l : Loc) (c : AuthRoleGrantPermissionReqC),
    (pbAuthRoleGrantPermissionReqO (GF := GF)).ownC l c ⊢ |={⊤}=>
      (pbAuthRoleGrantPermissionReqC (GF := GF)).data.roC l c

/-- **`authpb.Permission`'s freeze law** (#37's, to come): the client's owned permission literal frozen
before it is put in the request. -/
abbrev permFreezeLaw : Prop :=
  ∀ (l : Loc) (c : PermC), (pbPermO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbPermC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The producer's route to the restated `send`** (the old `send` does not give it: see the header): the
client's literal, its `Perm` an owned `Permission` with no unknown fields, frozen by `Permission`'s freeze
law, and the request's intro law. -/
theorem authRoleGrantPermissionReqSendU_of_lit (hpf : permFreezeLaw (GF := GF)) (l : Loc)
    (v : etcdserverpb.AuthRoleGrantPermissionRequest) (p : PermC) (du : DFrac)
    (hpu : p.uf = []) (hk : p.key.length < 2 ^ 63 - 1)
    (hw : v.Name'.length + p.key.length + p.rangeEnd.length + wireSlack < grpcMsgMax) :
    l ↦ v ∗ (pbPermO (GF := GF)).ownC v.Perm' p ∗ v.unknownFields' ↦*{du} ([] : List w8) ⊢
      |={⊤}=> authRoleGrantPermissionReqSendU (GF := GF) l (v.Name', ⟨p.permType, p.key, p.rangeEnd⟩) := by
  have hf : (pbPermO (GF := GF)).ownC v.Perm' p ⊢ |={⊤}=> optGrPerm (GF := GF) v.Perm' (some p) := hpf _ _
  have hi := authRoleGrantPermissionReqOwnC_intro (GF := GF) l v (some p) du [] (ufWire_nil _)
  iintro ⟨Hl, Hp, Hu⟩
  imod hf $$ Hp with Hp
  ihave Ho := hi $$ [Hl Hp Hu]
  · iframe
  imodintro
  unfold authRoleGrantPermissionReqSendU
  simp only [pbAuthRoleGrantPermissionReqO_ownC_eq]
  iexists (⟨v.Name', some p, []⟩ : AuthRoleGrantPermissionReqC)
  iframe Ho
  ipureintro
  refine ⟨rfl, rfl, ⟨p, rfl, hk⟩, ?_, hw⟩
  intro p' hp'
  simp only [Option.some.injEq] at hp'
  rw [← hp']; exact hpu

open Iris.ProofMode in
/-- **The restated `pbAuthRoleGrantPermissionRequest` is protobuf's codec at
`pbAuthRoleGrantPermissionReqC`** (given the request's freeze law). -/
theorem pbAuthRoleGrantPermissionRequestU_codecAt (hfz : authRoleGrantPermissionReqFreezeLaw (GF := GF)) :
    (pbAuthRoleGrantPermissionRequestU (GF := GF)).CodecAtE authRoleGrantPermissionReqEncU
      pbAuthRoleGrantPermissionReqC pbAuthRoleGrantPermissionReqO authRoleGrantPermissionReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hok, huf, -⟩, rfl⟩
    exact ⟨c, rfl, hok, (pbAuthRoleGrantPermissionReqC_ufValid c).2 huf, rfl⟩
  · -- the sender's message: owned, comes back
    intro l m
    rw [pbAuthRoleGrantPermissionRequestU_send]
    unfold authRoleGrantPermissionReqSendU
    simp only [pbAuthRoleGrantPermissionReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf, hok, hpu, hb⟩ := Hv
    rcases id hok with ⟨p, hp, -⟩
    have hval : authRoleGrantPermissionReqUfValid c := by
      refine ⟨by rw [huf]; exact ufWire_nil _, fun o ho => ?_⟩
      rw [hpu o ho]; exact ufWire_nil _
    iexists PbHold.own, c
    rw [pbHeld_authRoleGrantPermissionReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨c, rfl, ⟨hm, hval, huf, hok, hpu, hb⟩, rfl⟩,
        fun hw => authRoleGrantPermissionReqSize_le c p hp huf (hpu p hp) hw⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf, hok, hpu, hb⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionRequest)) ⊢
      authRoleGrantPermissionReqAny l
    unfold authRoleGrantPermissionReqAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the request's freeze law
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨h8', hu', huf, hok', hpu, hb⟩, heq⟩ := henc
    have hcc : c' = c := huniq c' h8' ((pbAuthRoleGrantPermissionReqC_ufValid c').2 hu') heq.symm
    subst hcc
    have hsz : authRoleGrantPermissionReqSize c' < grpcMsgMax := by
      obtain ⟨p, hp, -⟩ := hok'
      exact Nat.lt_of_le_of_lt (authRoleGrantPermissionReqSize_le c' p hp huf (hpu p hp) hb) hb
    have hfz' : authRoleGrantPermissionReqOwnC l c' ⊢ |={⊤}=> authRoleGrantPermissionReqRoC (GF := GF) l c' :=
      hfz l c'
    change authRoleGrantPermissionReqOwnC l c' ⊢
      |={⊤}=> authRoleGrantPermissionReqRecvU l (authRoleGrantPermissionReqToM c') ∗ iprop(True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold authRoleGrantPermissionReqRecvU
      simp only [pbAuthRoleGrantPermissionReqC_roC]
      iexists c'
      isplitl [Hr]
      · iexact Hr
      · ipureintro; exact ⟨rfl, hok', huf, hsz⟩
    · ipureintro; trivial

open Iris.ProofMode in
/-- **The restated `recv` gives the old one** (since 2026-12-23: `auth.ownPermW`'s hidden cells are in
protobuf's invariant). -/
theorem authRoleGrantPermissionReq_recvU_recv (l : Loc) (m : GoString × auth.PermW) :
    authRoleGrantPermissionReqRecvU (GF := GF) l m ⊢ (pbAuthRoleGrantPermissionRequest (GF := GF)).recv l m := by
  simp only [pbAuthRoleGrantPermissionRequest]
  unfold authRoleGrantPermissionReqRecvU auth.roleGrantPermissionReqIs
  simp only [pbAuthRoleGrantPermissionReqC_roC]
  unfold authRoleGrantPermissionReqRoC authRoleGrantPermissionReqSubs
  iintro ⟨%c, ⟨%Hnn, ⟨%po, #HN, #HP, #Ho⟩, #Hm', -⟩, %Hm⟩
  obtain ⟨rfl, ⟨p, hp, hk⟩, -, -⟩ := Hm
  rw [hp]
  simp only [optGrPerm, authRoleGrantPermissionReqToM, grPermWOf, hp, Option.getD_some]
  iunfold pbMsg at Hm'
  icases Hm' with ⟨-, #Hu, -⟩
  isplitr
  · isplitr
    · ipureintro; exact Hnn
    isplitr
    · iexact HN
    iexists po
    isplitr
    · iexact HP
    · iapply auth.ownPermW_of_roC po p hk $$ Ho
  iexists c.uf
  unfold EtcdPb.pbUfRo
  iexact Hu

end defs

end EtcdGrove
end Perennial
