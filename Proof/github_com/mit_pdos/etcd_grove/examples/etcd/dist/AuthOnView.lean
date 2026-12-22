/- Lean-first (no Rocq counterpart).

**The auth-on view's vocabulary** (#84 part 2, AO2, `notes/p2-AO.md` §1 "The entries, and what binds them to Γ"):
what the auth-on entries of `etcdSvcOn Γ mid` are written in, at the view's names only (`Γ.kv`, its requested log
`Γ.kv.rlog`), and the two bridges every entry's lemmas use.

- `hdrBindV γl tok hm`: a stamped header's user at the view. The empty user, or the call's token `tok` is
  `token` and either bound to the user by the log (`tokLogD γl`, C1's binding), or of the simple shape at index
  `0` (`¬ auth.tokIdxPos`: `authStore.WithRoot`'s internal root token, which R1 restated leaves to the member). No TLS
  identity (`T := False`): nothing of a member's names.
- `histAuV`, `adminRepliedV`: `histAu` and `v3rpc.adminReplied` at the view (the requested log `γl` in place of
  the member's `ServerRaftNames`; the member's publication `pubAfterM` dropped).
- `userTokP γl P t`, `tokAttV γl P om tok`: C1's token binding in its corrected form (bound to the principal
  `P = principalOf cfg`'s user; `notes/p2-AO-C1.md` §2, pending OK #84 7440309631), and what a client knows of an
  attempt's token (`attemptTokOk_elim` at it): one the log binds to `P`'s user, or the context's own (`om`).

The bridges, each taking the member fact it needs as a NAMED hypothesis (never a law over an existentially
chosen name):

- **Server side** (member ⊢ view) uses `hdrBindV_of_R1Upd` to look up the issued token before commit,
  `authHistAuT_of_V`; `adminReplied_V` (also
  `srvRaftLogInv`: the member's committed log converted to the requested one, `srvReqLogLb_of_rlogLb`, so an
  update; and the start's index bound `hc`).
- **Client side** (view ⊢ `authd`'s posts): `userOk_of_bindV` (from `tokAttV` and `outTokOk`), `histAuV_of_D`,
  `adminRepliedD_of_V`. C1's draft bound a client's tokens to `cfg.Username'`, which is not `principalOf cfg`'s
  user when the password is empty (`notes/p2-AO.md`, "AO2 group 1"); `tokAttV` is stated at the corrected
  binding.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthViewDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnceDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TokLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVCongrOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

/-! ## Pure facts -/

section pure
variable [GooseExts]

/-- The KV fold as `adminDoneM`/`adminPropRes` spell it (lease timing S5 stage B: over the claim-masked
log, `kvFold`'s definition). -/
theorem kvRaftOfOn_kvFold (γk : KVNames) (L : List EntryModel) :
    kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (claimMask γk.c0 L) = kvFold γk L := rfl

/-- **An admin request's success at two logs with the same fold** (the member's committed log and the view's
requested one; congruent names). -/
theorem adminDoneM_transfer (γk γk' : KVNames) (rq : apply.IRRModel) (A B : List EntryModel)
    (hf : kvFold γk A = kvFold γk' B) (h : adminDoneM true γk rq A) : adminDoneM true γk' rq B := by
  simpa only [adminDoneM, kvRaftOfOn_kvFold, hf] using h

end pure

/-! ## The vocabulary -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The context's own token is no issued one** (`outTokOk`'s two cases, at the metadata as grpc delivers
it): none, or (an anonymous client only) one without the simple shape. -/
theorem mdTokenOf_outTokOk (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (token : GoString)
    (ht : auth.mdTokenOf (metadata.mdNorm om) = some token) : P = none ∧ ¬ auth.tokShape token := by
  rw [auth.mdTokenOf_eq, mdGet_mdNorm, mdGet_mdNorm] at ht
  rcases ho with ⟨h1, h2⟩ | ⟨hP, hv⟩
  · simp [h1, h2] at ht
  refine ⟨hP, ?_⟩
  by_cases h1 : metadata.mdVals om go!"token" = []
  · rw [if_pos h1] at ht
    by_cases h2 : metadata.mdVals om go!"authorization" = []
    · rw [if_pos h2] at ht; simp at ht
    · rw [if_neg h2] at ht
      cases hv2 : metadata.mdVals om go!"authorization" with
      | nil => exact absurd hv2 h2
      | cons v l =>
        rw [hv2] at ht
        simp only [Option.some.injEq] at ht
        subst ht
        exact hv go!"authorization" (by simp) v (by rw [hv2]; simp)
  · rw [if_neg h1] at ht
    cases hv1 : metadata.mdVals om go!"token" with
    | nil => exact absurd hv1 h1
    | cons v l =>
      rw [hv1] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      exact hv go!"token" (by simp) v (by rw [hv1]; simp)

instance adminQh_persistent (γk : KVNames) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF)
    (hm : apply.HeaderModel) (L : List EntryModel) : Persistent (adminQh (GF := GF) γk rq Q hm L) := by
  unfold adminQh adminPropRes; infer_instance

-- (moved to `SvcOnDefs.lean`, #84 part 2 AO3: the table's entries, heap-free)

/-- **C1's token binding, corrected** (`notes/p2-AO-C1.md` §2, pending OK #84 7440309631; persistent): the token
`t` is bound by the log to the principal `P`'s user (`P = principalOf cfg`: a client with no principal binds no
token, as it sends none, `client.go:409-413`: no token bundle without both a user name and a password). -/
def userTokP (cl : Option Cluster) (P : Option GoString) (t : GoString) : IProp GF :=
  iprop(∃ u : GoString, ⌜P = some u⌝ ∗ tokCmtV cl t u)

instance userTokP_persistent (cl : Option Cluster) (P : Option GoString) (t : GoString) :
    Persistent (userTokP (GF := GF) cl P t) := by
  unfold userTokP; infer_instance

/-- **What a client knows of an attempt's token** (persistent; `attemptTokOk_elim`'s two cases at the corrected
binding `userTokP cl P`): one the log binds to the principal's user (sent with an optional `"Bearer "` prefix),
or the context's own (of the outgoing metadata `om`, as grpc delivers it). -/
def tokAttV (cl : Option Cluster) (P : Option GoString) (om : GrpcMd) (tok : Option GoString) : IProp GF :=
  iprop((∃ t : GoString, ⌜tok = some (strings.trimPrefix t go!"Bearer ")⌝ ∗ □ userTokP cl P t) ∨
    ⌜tok = auth.mdTokenOf (metadata.mdNorm om)⌝)

instance tokAttV_persistent (cl : Option Cluster) (P : Option GoString) (om : GrpcMd) (tok : Option GoString) :
    Persistent (tokAttV (GF := GF) cl P om tok) := by
  unfold tokAttV; infer_instance

/-! ## Lemmas on the vocabulary -/

/-- `histAu` is `□ histAuV` at its requested log's name. -/
theorem histAu_eq_V (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    histAu γ γk Gb rq₀ Q = iprop(□ histAuV γ.raft.log γk Gb rq₀ Q) := rfl

/-- `histAu1` is `histAuV` at its requested log's name (#101 item 6). -/
theorem histAu1_eq_V (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    histAu1 γ γk Gb rq₀ Q = histAuV γ.raft.log γk Gb rq₀ Q := rfl

/-- `histAuV` at congruent names with the same auth history. -/
theorem histAuV_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (hh : γk.hist = γk'.hist) (γl : GName)
    (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    histAuV (GF := GF) γl γk Gb rq₀ Q = histAuV γl γk' Gb rq₀ Q := by
  have hs : admStates γk = admStates γk' := funext (admStates_kvCongr h)
  unfold histAuV authHistView
  simp only [hs, hh]

/-- `histAuV` told a weaker header bound, under a persistent hypothesis (`histAu_mono_with`'s). -/
theorem histAuV_mono_with (γl : GName) (γk : KVNames) (Gb Gb' : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (P : IProp GF) [Persistent P]
    (h : ∀ hm, P ∗ Gb hm ⊢ Gb' hm) :
    P ∗ histAuV (GF := GF) γl γk Gb' rq₀ Q ⊢ histAuV γl γk Gb rq₀ Q := by
  unfold histAuV
  iintro ⟨#HP, H⟩
  iapply aupd_post_mono_with P
  rotate_left
  · iframe HP H
  intro x y
  rcases x with ⟨hs, ⟨⟩⟩
  simp only [Std.Tele.app]
  iintro ⟨#HP, %hm, %L, %e, Hb, Hr⟩
  iexists hm, L, e
  iframe Hr
  iapply h $$ [Hb]
  iframe HP Hb

/-- `adminQh` at two logs with the same fold and history, at names with the same history's name. -/
theorem adminQh_transfer (γk γk' : KVNames) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF)
    (hm : apply.HeaderModel) (A B : List EntryModel) (hf : kvFold γk A = kvFold γk' B)
    (hs : admStates γk A = admStates γk' B) (hh : γk.hist = γk'.hist) :
    adminQh (GF := GF) γk rq Q hm A ⊢ adminQh γk' rq Q hm B := by
  unfold adminQh adminPropRes adminRecRes admRec kvAuth
  simp only [kvRaftOfOn_kvFold, hf, hs, authHistLb_hist hh]
  exact .rfl

/-- A log binding has the simple shape. -/
theorem tokShape_of_tokLogD (γl : GName) (t u : GoString) :
    tokLogD (GF := GF) γl t u ⊢ ⌜auth.tokShape t⌝ := by
  unfold tokLogD
  iintro ⟨%L, %i, %m, %am, -, %H⟩
  ipureintro
  exact H.2.2.2.2.1

/-! ## Server side: a member's facts give the view's -/

/-- Resolve a stamped header under a mask containing the serving generation's token registry. -/
theorem hdrBindV_of_R1Upd (T : IProp GF) (γa : auth.AuthNames) (cl : Option Cluster) (tok : Option GoString)
    (hm : apply.HeaderModel) (E : CoPset) (hE : (↑tokCmtN : CoPset) ⊆ E) :
    □ (T -∗ False) ∗ R1Upd γa cl ∗ v3rpc.hdrBoundT T (.on γa) tok hm ⊢ |={E}=> hdrBindV cl tok hm := by
  unfold v3rpc.hdrBoundT hdrBindV R1Upd
  simp only [auth.tokOk]
  iintro ⟨#HT, #HR, (%h | (⟨%tk, %ht, #Hk⟩ | HTt))⟩
  · imodintro; ileft; ipureintro; exact h
  · ihave %Hsh := auth.tokIssued_shape γa tk hm.username $$ Hk
    by_cases hpos : auth.tokIdxPos tk
    · imod HR $$ %E %tk %hm.username %hE Hk %hpos with #Hc
      imodintro
      iright
      iexists tk
      isplitl []
      · ipureintro; exact ht
      iright; iexact Hc
    · imodintro
      iright
      iexists tk
      isplitl []
      · ipureintro; exact ht
      ileft; ipureintro; exact ⟨Hsh, hpos⟩
  · iexfalso; iapply HT $$ HTt

/-- Supply the header conversion before a proposal opens the client update. -/
theorem hdrBindV_conv_of_R1Upd (T : IProp GF) (M : auth.AuthMode) (γa : auth.AuthNames) (hM : M = .on γa)
    (cl : Option Cluster) (tok : Option GoString) :
    (□ (T -∗ False) ∗ R1Upd γa cl) ⊢ grantConv (v3rpc.hdrBoundT T M tok) (hdrBindV cl tok) := by
  subst hM
  unfold grantConv
  iintro ⟨#HT, #HR⟩ !> %hm #Hb
  imod hdrBindV_of_R1Upd T γa cl tok hm ⊤ CoPset.subseteq_top $$ [$HT $HR $Hb] with #H
  imodintro; iintro !>; iexact H

/-- **The view's history update gives the member's** (`v3rpc.authHistAuT`), for a member whose auth mode is
`.on γa` (`hM`), whose KV names are congruent to the view's `γk` with its history (`hk`, `hh`), whose requested
log is the view's (`hr`), under `memberUpOn`'s `□ (T -∗ False)` and R1. -/
theorem authHistAuT_of_V (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (γa : auth.AuthNames) (γk : KVNames) (hM : E.authMode = .on γa) (hk : kvCongr ρ.kv γk)
    (hh : ρ.kv.hist = γk.hist) (hr : ρ.raft.raft.log = γk.rlog) (cl : Option Cluster) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    (□ (T -∗ False) ∗ R1Upd γa cl) ∗ histAuV γk.rlog γk (hdrBindV cl tok) rq Q ⊢
      v3rpc.authHistAuT T E ρ tok rq Q := by
  unfold v3rpc.authHistAuT
  iintro ⟨#HM, H⟩
  iexists (hdrBindV cl tok)
  isplitr
  · iapply hdrBindV_conv_of_R1Upd T E.authMode γa hM cl tok $$ HM
  rw [histAu1_eq_V, hr, histAuV_kvCongr hk hh]
  iexact H

/-- `authHistAuT_of_V` for any of the requests `rq m` (`v3rpc.authHistAuTF`). -/
theorem authHistAuTF_of_V {M : Type} (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (γa : auth.AuthNames) (γk : KVNames) (hM : E.authMode = .on γa) (hk : kvCongr ρ.kv γk)
    (hh : ρ.kv.hist = γk.hist) (hr : ρ.raft.raft.log = γk.rlog) (cl : Option Cluster) (tok : Option GoString)
    (C : M → Prop) (rq : M → apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    (□ (T -∗ False) ∗ R1Upd γa cl) ∗ (∀ m : M, ⌜C m⌝ → histAuV γk.rlog γk (hdrBindV cl tok) (rq m) Q) ⊢
      v3rpc.authHistAuTF T E ρ tok C rq Q := by
  unfold v3rpc.authHistAuTF
  iintro ⟨#HM, H⟩
  iexists (hdrBindV cl tok)
  isplitr
  · iapply hdrBindV_conv_of_R1Upd T E.authMode γa hM cl tok $$ HM
  iintro %m %hm
  rw [histAu1_eq_V, hr, histAuV_kvCongr hk hh]
  iapply H; ipureintro; exact hm

/-- **The view's history update is the member's, as the client's resource** (`v3rpc.authHistAuR`; #101 item 6,
2026-12-22), under the hypotheses of `authHistAuT_of_V`: at the binding `hdrBindV cl tok`, chosen before the update is
given up. -/
theorem authHistAuR_of_V (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (γa : auth.AuthNames) (γk : KVNames) (hM : E.authMode = .on γa) (hk : kvCongr ρ.kv γk)
    (hh : ρ.kv.hist = γk.hist) (hr : ρ.raft.raft.log = γk.rlog) (cl : Option Cluster) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    (□ (T -∗ False) ∗ R1Upd γa cl) ⊢
      v3rpc.authHistAuR T E ρ tok rq Q (histAuV γk.rlog γk (hdrBindV cl tok) rq Q) := by
  unfold v3rpc.authHistAuR
  iintro #HM
  iexists (hdrBindV cl tok)
  isplitr
  · iapply hdrBindV_conv_of_R1Upd T E.authMode γa hM cl tok $$ HM
  rw [histAu1_eq_V, hr, histAuV_kvCongr hk hh]
  iintro !> H
  iexact H

/-- `authHistAuR_of_V` for any of the requests `rq m` (`v3rpc.authHistAuRF`). -/
theorem authHistAuRF_of_V {M : Type} (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (γa : auth.AuthNames) (γk : KVNames) (hM : E.authMode = .on γa) (hk : kvCongr ρ.kv γk)
    (hh : ρ.kv.hist = γk.hist) (hr : ρ.raft.raft.log = γk.rlog) (cl : Option Cluster) (tok : Option GoString)
    (C : M → Prop) (rq : M → apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    (□ (T -∗ False) ∗ R1Upd γa cl) ⊢
      v3rpc.authHistAuRF T E ρ tok C rq Q
        iprop(∀ m : M, ⌜C m⌝ → histAuV γk.rlog γk (hdrBindV cl tok) (rq m) Q) := by
  unfold v3rpc.authHistAuRF
  iintro #HM
  iexists (hdrBindV cl tok)
  isplitr
  · iapply hdrBindV_conv_of_R1Upd T E.authMode γa hM cl tok $$ HM
  iintro !> H %m %hm
  rw [histAu1_eq_V, hr, histAuV_kvCongr hk hh]
  iapply H; ipureintro; exact hm

/-- **A member's admin reply gives the view's** (after an update), under the hypotheses of `authHistAuT_of_V`:
at the reply's prefix of the requested log above the caller's `L₀` (`reqLbRes`, #101 item 6 S2, 2026-12-21;
until then the member's committed prefix converted to the requested one, `srvReqLogLb_of_rlogLb`, at the member's
`srvRaftLogInv` and the start's index bound `hc`, which the statement keeps). -/
theorem adminReplied_V (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (γa : auth.AuthNames) (γk : KVNames) (hM : E.authMode = .on γa) (hk : kvCongr ρ.kv γk)
    (hh : ρ.kv.hist = γk.hist) (hr : ρ.raft.raft.log = γk.rlog) (_hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0)
    (cl : Option Cluster) (tok : Option GoString) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF)
    (L₀ : List EntryModel) :
    (□ (T -∗ False) ∗ R1Upd γa cl ∗ srvRaftLogInv ρ.raft) ∗ v3rpc.adminReplied T E ρ tok rq Q L₀ ⊢
      |={⊤}=> adminRepliedV γk.rlog cl γk tok rq Q L₀ := by
  iintro ⟨⟨#HT, #HR, -⟩, H⟩
  iunfold v3rpc.adminReplied at H
  icases H with ⟨%hm, %rq', %L, %Hp, -, -, #Hq, #Hb⟩
  obtain ⟨rfl, hd⟩ := Hp
  iunfold adminQhL at Hq
  icases Hq with ⟨#Hq, #Hlb⟩
  iunfold reqLbRes at Hlb
  icases Hlb with ⟨%Lr, #HLr, %Hlr⟩
  obtain ⟨hpre, hfr, hsr⟩ := Hlr
  imod hdrBindV_of_R1Upd T γa cl tok hm ⊤ CoPset.subseteq_top $$ [Hb] with #HbV
  · iframe HT HR; rw [← hM]; iexact Hb
  have hf : kvFold ρ.kv L = kvFold γk Lr := hfr.symm.trans (kvFold_kvCongr hk Lr)
  have hs : admStates ρ.kv L = admStates γk Lr := hsr.symm.trans (admStates_kvCongr hk Lr)
  imodintro
  unfold adminRepliedV
  iexists hm, Lr
  isplitr
  · ipureintro; exact ⟨hpre, adminDoneM_transfer ρ.kv γk _ L Lr hf hd⟩
  isplitr
  · rw [← hr]; iexact HLr
  isplitr
  · iapply (adminQh_transfer ρ.kv γk rq Q hm L Lr hf hs hh) $$ Hq
  iexact HbV

/-! ## Client side: the view's facts give `authd`'s -/

/-- **A header bound at the view is the principal's user or the empty one**, for an attempt whose token the
client knows (`tokAttV`: bound to the principal `P`'s user) and a context sending no issued
token (`outTokOk`). -/
theorem userOk_of_bindV (cl : Option Cluster) (P : Option GoString)
    (om : GrpcMd) (ho : outTokOk P om) (tok : Option GoString) (hm : apply.HeaderModel) :
    tokAttV (GF := GF) cl P om tok ∗ hdrBindV cl tok hm ⊢ (⌜userOk P hm.username⌝ : IProp GF) := by
  unfold tokAttV hdrBindV userTokP
  iintro ⟨Ha, (%h | ⟨%tk, %htk, Hb⟩)⟩
  · ipureintro; exact Or.inl h
  icases Ha with (⟨%t, %ht, %u, %hPu, #HL⟩ | %ht)
  · ihave %Hs := tokShape_of_tokCmtV cl t u $$ HL
    rw [auth.tokShape_trimBearer t Hs, htk] at ht
    obtain rfl := Option.some.inj ht
    icases Hb with (%Hn | #Hb)
    · ihave %Hp := tokIdxPos_of_tokCmtV cl tk u $$ HL
      exact absurd Hp Hn.2
    · ihave %Heq := tokCmtV_agree cl tk hm.username u $$ [Hb HL]
      · iframe Hb HL
      ipureintro; right; rw [Heq]; exact hPu
  · rw [htk] at ht
    obtain ⟨-, hns⟩ := mdTokenOf_outTokOk P om ho tk ht.symm
    icases Hb with (%Hn | #Hb)
    · exact absurd Hn.1 hns
    · ihave %Hs := tokShape_of_tokCmtV cl tk hm.username $$ Hb
      exact absurd Hs hns

/-- **The client's history update meets the view's**, at an attempt whose token the client knows: the
client's update (`authd`'s premise, told `userOk P`) is one told the view's binding. -/
theorem histAuV_of_D (γR : ServerRaftNames) (γk : KVNames) (hr : γR.raft.log = γk.rlog)
    (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (cl : Option Cluster)
    (tok : Option GoString) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    tokAttV cl P om tok ∗ histAu γR γk (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ⊢
      histAuV γk.rlog γk (hdrBindV cl tok) rq Q := by
  rw [histAu_eq_V, hr]
  iintro ⟨#Ht, #H⟩
  iapply (histAuV_mono_with γk.rlog γk _ _ rq Q _ (fun hm => userOk_of_bindV cl P om ho tok hm))
  iframe Ht H

/-- **The view's admin reply gives `authd`'s** (`adminRepliedD`), at the member `mid` that served the call. -/
theorem adminRepliedD_of_V [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (mid : w64) (tok : Option GoString) (rq : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    servedBy eps Γ mid ∗ tokAttV Γ.cl P om tok ∗ adminRepliedV Γ.kv.rlog Γ.cl Γ.kv tok rq Q L₀ ⊢
      adminRepliedD eps Γ γR P rq Q := by
  rw [adminRepliedD_eq eps Γ γR P rq Q true rfl]
  unfold adminRepliedV
  iintro ⟨Hs, #Ha, %hm, %L, %Hd, #HL, #Hq, #Hb⟩
  ihave %Hu := userOk_of_bindV Γ.cl P om ho tok hm $$ [Ha Hb]
  · iframe Ha Hb
  iexists mid, hm, apply.withHeader rq hm, L
  iframe Hs Hq
  isplitr
  · ipureintro; exact ⟨irrWireOf_of_eq _ _ rfl, Hd.2, Hu⟩
  unfold srvReqLogLb; rw [hr]; iexact HL

/-- **The view's admin reply above `L₀` gives `authd`'s above `L₀`** (`adminRepliedDL`, #101 item 6 S2,
2026-12-21), at the member `mid` that served the call. -/
theorem adminRepliedDL_of_V [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (mid : w64) (tok : Option GoString) (rq : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    servedBy eps Γ mid ∗ tokAttV Γ.cl P om tok ∗ adminRepliedV Γ.kv.rlog Γ.cl Γ.kv tok rq Q L₀ ⊢
      adminRepliedDL eps Γ γR P rq Q L₀ := by
  unfold adminRepliedDL adminRepliedV
  iintro ⟨Hs, #Ha, %hm, %L, %Hd, #HL, #Hq, #Hb⟩
  ihave %Hu := userOk_of_bindV Γ.cl P om ho tok hm $$ [Ha Hb]
  · iframe Ha Hb
  iexists mid, hm, apply.withHeader rq hm, L
  iframe Hs Hq
  isplitr
  · ipureintro; exact ⟨Hd.1, irrWireOf_of_eq _ _ rfl, Hd.2, Hu⟩
  unfold srvReqLogLb; rw [hr]; iexact HL

/-- `adminRepliedD_of_V` for `UserAdd`'s reply. -/
theorem userAddRepliedD_of_V [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (mid : w64) (tok : Option GoString) (name : GoString)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    servedBy eps Γ mid ∗ tokAttV Γ.cl P om tok ∗ userAddRepliedV Γ.kv.rlog Γ.cl Γ.kv tok name Q L₀ ⊢
      ∃ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
        adminRepliedD eps Γ γR P (irrUserAdd um) Q := by
  unfold userAddRepliedV
  iintro ⟨Hs, #Ha, %um, %Hum, #Hr⟩
  iexists um
  isplitr
  · ipureintro; exact Hum
  iapply (adminRepliedD_of_V eps Γ γR hr P om ho mid tok (irrUserAdd um) Q L₀) $$ [Hs Ha Hr]
  iframe Hs Ha Hr

end defs

end authon
end etcd_dist
end EtcdGrove
end Perennial
