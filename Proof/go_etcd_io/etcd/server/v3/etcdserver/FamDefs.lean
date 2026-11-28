/-
(etcd#21401, pr-nocrash follow-up 4) **A family's rounds**: `Authenticate`'s retry loop proposes
under the interceptor's request id `x` once per round; the rounds are a family (`authnFamRq`), the
id claimed for the family at the first round (`srv_claim_mint_fam`), registered again at each round
(a non-final registration, its slot given back by its escrow once the round's result arrived), its
data's tokens discarded (`srvPropDup`: rounds may propose the same bytes). The round's token
(`famTok`) and the round's data's relation to the family's first data (`famOk`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthEntry

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- The header `processInternalRaftRequestOnce` sets on an `Authenticate` request under the request
id `x` (`&pb.RequestHeader{ID: requestID}`: no user, no auth revision). -/
def famHdr (x : w64) : apply.HeaderModel := ⟨x, [], 0⟩

/-- **The family's first data `d0`, of the round with the simple token `pre0`** (pure): the encoding
of the request `Authenticate` proposed then, under the family's header. -/
def famOk (name : GoString) (x : w64) : Option (List w8 × GName × GoString) → Prop
  | none => True
  | some (d0, _, pre0) =>
    apply.irrDecode d0 = some (apply.withHeader (irrAuthenticate ⟨name, [], pre0⟩) (famHdr x))

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A round's token** under the request id `x` (exclusive): before the first round, the id
fresh (`idFresh`: nobody's claim, the wait slot); after a round, the id's slot (given back by the
round's registration's escrow) and the id claimed by the incarnation for the family of the first
round's data `d0`. -/
def famTok (ρ : ReqNames) (x : w64) : Option (List w8 × GName × GoString) → IProp GF
  | none => idFresh ρ.ids x
  | some (d0, γf, _) => iprop(idSlot ρ.ids x ∗ ⌜idPfx x = ρ.ids.pfx⌝ ∗
      x ↪[ρ.ids.issued]□ (some (d0, γf, ρ.ids.key, true) : Option IdClaimV))

theorem famTok_none (ρ : ReqNames) (x : w64) : famTok (GF := GF) ρ x none = idFresh ρ.ids x := rfl

theorem famTok_some (ρ : ReqNames) (x : w64) (d0 : List w8) (γf : GName) (pre0 : GoString) :
    famTok (GF := GF) ρ x (some (d0, γf, pre0)) = iprop(idSlot ρ.ids x ∗ ⌜idPfx x = ρ.ids.pfx⌝ ∗
      x ↪[ρ.ids.issued]□ (some (d0, γf, ρ.ids.key, true) : Option IdClaimV)) := rfl

end defs

/-- The family's rounds are a family: the requests of two rounds under the family's header differ
only in their simple tokens. -/
theorem famSib_rounds (name pre0 pre : GoString) (x : w64) (d0 d : List w8)
    (h0 : apply.irrDecode d0 = some (apply.withHeader (irrAuthenticate ⟨name, [], pre0⟩) (famHdr x)))
    (h : apply.irrDecode d = some (apply.withHeader (irrAuthenticate ⟨name, [], pre⟩) (famHdr x))) :
    famSib d0 d := by
  refine ⟨_, _, h0, h, ?_⟩
  refine ⟨?_, rfl, ?_⟩
  · exact ⟨(⟨name, [], pre⟩ : apply.AuthenticateModel), (⟨name, [], pre0⟩ : apply.AuthenticateModel),
      rfl, rfl, rfl⟩
  · rfl

/-- A request of the family of an `Authenticate` of `name` (with a password cleared) under the
family's header is one too, with some simple token. -/
theorem famSib_rq (name pre0 : GoString) (x : w64) (d0 d : List w8) (rq : apply.IRRModel)
    (h0 : apply.irrDecode d0 = some (apply.withHeader (irrAuthenticate ⟨name, [], pre0⟩) (famHdr x)))
    (hs : famSib d0 d) (hd : apply.irrDecode d = some rq) :
    ∃ st : GoString, rq = apply.withHeader (irrAuthenticate ⟨name, [], st⟩) (famHdr x) := by
  obtain ⟨rq0', rq', h0', hd', ⟨am, am0, ha, ha0, heq⟩, -, -⟩ := hs
  have hr0 : rq0' = apply.withHeader (irrAuthenticate ⟨name, [], pre0⟩) (famHdr x) := by
    rw [h0] at h0'; exact (Option.some.inj h0').symm
  have hrq : rq' = rq := by rw [hd] at hd'; exact (Option.some.inj hd').symm
  rw [hrq] at ha heq
  rw [hr0] at heq
  have hau := congrArg apply.IRRModel.authenticate heq
  simp only [apply.withHeader, irrAuthenticate, apply.irrEmpty] at hau
  have hn : am.name = name ∧ am.password = [] := by
    injection hau with hau
    cases am
    simp only [apply.AuthenticateModel.mk.injEq] at hau
    exact ⟨hau.1.symm, hau.2.1.symm⟩
  refine ⟨am.simpleToken, ?_⟩
  have e1 : rq = { (apply.withHeader (irrAuthenticate ⟨name, [], pre0⟩) (famHdr x)) with
      authenticate := some am } := by
    rw [heq]; cases rq; simp_all
  rw [e1]
  obtain ⟨n, pw, st⟩ := am
  obtain ⟨hn1, hn2⟩ := hn
  simp only at hn1 hn2
  subst hn1 hn2
  rfl

end EtcdGrove
end Perennial
