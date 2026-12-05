/- Lean-first (no Rocq counterpart).

**The auth-on view's vocabulary** (#84 part 2, AO2, `notes/p2-AO.md` §1 "The entries, and what binds them to Γ"):
what the auth-on entries of `etcdSvcOn Γ mid` are written in, at the view's names only (`Γ.kv`, its requested log
`Γ.kv.rlog`), and the two bridges every entry's lemmas use.

- `hdrBindV γl tok hm`: a stamped header's user at the view. The empty user, or the call's token `tok` is
  `token` and either bound to the user by the log (`tokLogD γl`, C1's binding), or of the simple shape at index
  `0` (`¬ tokIdxPos`: `authStore.WithRoot`'s internal root token, which R1 restated leaves to the member). No TLS
  identity (`T := False`): nothing of a member's names.
- `histAuV`, `adminRepliedV`: `histAu` and `v3rpc.adminReplied` at the view (the requested log `γl` in place of
  the member's `ServerRaftNames`; the member's publication `pubAfterM` dropped).
- `userTokP γl P t`, `tokAttV γl P om tok`: C1's token binding in its corrected form (bound to the principal
  `P = principalOf cfg`'s user; `notes/p2-AO-C1.md` §2, pending OK #84 7440309631), and what a client knows of an
  attempt's token (`attemptTokOk_elim` at it): one the log binds to `P`'s user, or the context's own (`om`).

The bridges, each taking the member fact it needs as a NAMED hypothesis (never a law over an existentially
chosen name):

- **Server side** (member ⊢ view): `hdrBindV_of_T` (from `□ (T -∗ False)`, `memberUpOn`'s, and `R1At`, R1
  restated: `tokIssued γa t u ∗ ⌜tokIdxPos t⌝ ⊢ tokLogD γl t u`); `authHistAuT_of_V`; `adminReplied_V` (also
  `srvRaftLogInv`: the member's committed log converted to the requested one, `srvReqLogLb_of_rlogLb`, so an
  update; and the start's index bound `hc`).
- **Client side** (view ⊢ `authd`'s posts): `userOk_of_bindV` (from `tokAttV` and `outTokOk`), `histAuV_of_D`,
  `adminRepliedD_of_V`. C1's draft bound a client's tokens to `cfg.Username'`, which is not `principalOf cfg`'s
  user when the password is empty (`notes/p2-AO.md`, "AO2 group 1"); `tokAttV` is stated at the corrected
  binding.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthViewDist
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

/-- The KV fold as `adminDoneM`/`adminPropRes` spell it. -/
theorem kvRaftOfOn_kvFold (γk : KVNames) (L : List EntryModel) :
    kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L = kvFold γk L := rfl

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

/-- **R1 at a member, restated** (C1's review, `notes/p2-AO.md` "R1 restated"; persistent): every token the
member's authority `γa` issued at an index `≥ 1` is bound by the requested log `γl`. A member fact, owed by
the serving member (M1 + M2, waiting on the N3 lead); the bridges take it as a hypothesis. -/
def R1At (γa : auth.AuthNames) (γl : GName) : IProp GF :=
  iprop(□ (∀ (t u : GoString), auth.tokIssued γa t u -∗ ⌜tokIdxPos t⌝ -∗ tokLogD γl t u))

instance R1At_persistent (γa : auth.AuthNames) (γl : GName) : Persistent (R1At (GF := GF) γa γl) := by
  unfold R1At; infer_instance

/-- **A stamped header's user at the view** (persistent; see the file header): the empty user, or the call's
token is `token` and either the log binds it to the header's user, or it has the simple shape at index `0`
(`WithRoot`'s internal token: a member's own, which no client is given). -/
def hdrBindV (γl : GName) (tok : Option GoString) (hm : apply.HeaderModel) : IProp GF :=
  iprop(⌜hm.username = (zeroValDef : GoString)⌝ ∨ ∃ token : GoString, ⌜tok = some token⌝ ∗
    (⌜auth.tokShape token ∧ ¬ tokIdxPos token⌝ ∨ tokLogD γl token hm.username))

instance hdrBindV_persistent (γl : GName) (tok : Option GoString) (hm : apply.HeaderModel) :
    Persistent (hdrBindV (GF := GF) γl tok hm) := by
  unfold hdrBindV; infer_instance

/-- **`histAu` at the view** (`ProposeOn.lean`'s text, the requested log's name `γl` in place of a member's
`ServerRaftNames`: `srvReqLogLb γ` is `monoListLbOwn γ.raft.log`, `histAu_eq_V`). -/
def histAuV (γl : GName) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(□ AU <{ ∃∃ (hs : List auth.AuthState), authHistView γk hs }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
    <{ ∃ (hm : apply.HeaderModel) (L : List EntryModel) (e : EntryModel),
         Gb hm ∗ monoListLbOwn γl L ∗ monoListLbOwn γl (L ++ [e]) ∗
         ⌜apply.irrDecode e.data = some (apply.withHeader rq₀ hm) ∧ admStates γk L = hs ∧
          auth.adminOk (hs.getLastD srvAuthSt0)
            (some (auth.authInfoM (apply.principalOf (apply.withHeader rq₀ hm)))) ∧
          authDet (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0) ∧
          admStates γk (L ++ [e]) =
            hs ++ [adminNext (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0)]⌝ ∗
         authHistView γk (hs ++ [adminNext (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0)]),
       COMM □ Q hs }>)

instance histAuV_persistent (γl : GName) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    Persistent (histAuV (GF := GF) γl γk Gb rq₀ Q) := by
  unfold histAuV; infer_instance

/-- **What an admin call's success tells the caller, at the view** (persistent; `v3rpc.adminReplied` at the
view's names: the requested log `γl` in place of the member's committed one, the publication dropped, the
header bound by `hdrBindV`). -/
def adminRepliedV (γl : GName) (γk : KVNames) (tok : Option GoString) (rq : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel),
    ⌜adminDoneM true γk (apply.withHeader rq hm) L⌝ ∗ monoListLbOwn γl L ∗ adminQh γk rq Q hm L ∗
    hdrBindV γl tok hm)

instance adminRepliedV_persistent (γl : GName) (γk : KVNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    Persistent (adminRepliedV (GF := GF) γl γk tok rq Q) := by
  unfold adminRepliedV adminQh adminPropRes; infer_instance

/-- **What a successful `UserAdd` of `name` tells the caller, at the view** (`v3rpc.userAddReplied`'s). -/
def userAddRepliedV (γl : GName) (γk : KVNames) (tok : Option GoString) (name : GoString)
    (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(∃ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
    adminRepliedV γl γk tok (irrUserAdd um) Q)

instance userAddRepliedV_persistent (γl : GName) (γk : KVNames) (tok : Option GoString) (name : GoString)
    (Q : List auth.AuthState → IProp GF) : Persistent (userAddRepliedV (GF := GF) γl γk tok name Q) := by
  unfold userAddRepliedV; infer_instance

/-- **C1's token binding, corrected** (`notes/p2-AO-C1.md` §2, pending OK #84 7440309631; persistent): the token
`t` is bound by the log to the principal `P`'s user (`P = principalOf cfg`: a client with no principal binds no
token, as it sends none, `client.go:409-413`: no token bundle without both a user name and a password). -/
def userTokP (γl : GName) (P : Option GoString) (t : GoString) : IProp GF :=
  iprop(∃ u : GoString, ⌜P = some u⌝ ∗ tokLogD γl t u)

instance userTokP_persistent (γl : GName) (P : Option GoString) (t : GoString) :
    Persistent (userTokP (GF := GF) γl P t) := by
  unfold userTokP; infer_instance

/-- **What a client knows of an attempt's token** (persistent; `attemptTokOk_elim`'s two cases at the corrected
binding `userTokP γl P`): one the log binds to the principal's user (sent with an optional `"Bearer "` prefix),
or the context's own (of the outgoing metadata `om`, as grpc delivers it). -/
def tokAttV (γl : GName) (P : Option GoString) (om : GrpcMd) (tok : Option GoString) : IProp GF :=
  iprop((∃ t : GoString, ⌜tok = some (strings.trimPrefix t go!"Bearer ")⌝ ∗ □ userTokP γl P t) ∨
    ⌜tok = auth.mdTokenOf (metadata.mdNorm om)⌝)

instance tokAttV_persistent (γl : GName) (P : Option GoString) (om : GrpcMd) (tok : Option GoString) :
    Persistent (tokAttV (GF := GF) γl P om tok) := by
  unfold tokAttV; infer_instance

/-! ## Lemmas on the vocabulary -/

/-- `histAu` is `histAuV` at its requested log's name. -/
theorem histAu_eq_V (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    histAu γ γk Gb rq₀ Q = histAuV γ.raft.log γk Gb rq₀ Q := rfl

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
  iintro ⟨#HP, #H⟩
  imodintro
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

/-- **A member's header binding gives the view's** (`hdrBoundT` at the member's mode `M = .on γa`): its TLS
disjunct refuted by `□ (T -∗ False)`, its token one `γa` issued, so bound by the log (`R1At`) if its index is
`≥ 1`, and of the shape at index `0` otherwise. -/
theorem hdrBindV_of_T (T : IProp GF) (M : auth.AuthMode) (γa : auth.AuthNames) (hM : M = .on γa)
    (γl : GName) (tok : Option GoString) (hm : apply.HeaderModel) :
    (□ (T -∗ False) ∗ R1At γa γl) ∗ v3rpc.hdrBoundT T M tok hm ⊢ hdrBindV γl tok hm := by
  subst hM
  unfold v3rpc.hdrBoundT hdrBindV R1At
  simp only [auth.tokOk]
  iintro ⟨⟨#HT, #HR⟩, (%h | (⟨%tk, %ht, #Hk⟩ | HTt))⟩
  · ileft; ipureintro; exact h
  · iright
    iexists tk
    isplitl []
    · ipureintro; exact ht
    ihave %Hsh := auth.tokIssued_shape γa tk hm.username $$ Hk
    by_cases hpos : tokIdxPos tk
    · iright
      iapply HR $$ Hk
      ipureintro; exact hpos
    · ileft; ipureintro; exact ⟨Hsh, hpos⟩
  · iexfalso; iapply HT $$ HTt

/-- **The view's history update gives the member's** (`v3rpc.authHistAuT`), for a member whose auth mode is
`.on γa` (`hM`), whose KV names are congruent to the view's `γk` with its history (`hk`, `hh`), whose requested
log is the view's (`hr`), under `memberUpOn`'s `□ (T -∗ False)` and R1. -/
theorem authHistAuT_of_V (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (γa : auth.AuthNames) (γk : KVNames) (hM : E.authMode = .on γa) (hk : kvCongr ρ.kv γk)
    (hh : ρ.kv.hist = γk.hist) (hr : ρ.raft.raft.log = γk.rlog) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    (□ (T -∗ False) ∗ R1At γa γk.rlog) ∗ histAuV γk.rlog γk (hdrBindV γk.rlog tok) rq Q ⊢
      v3rpc.authHistAuT T E ρ tok rq Q := by
  unfold v3rpc.authHistAuT
  rw [histAu_eq_V, hr, histAuV_kvCongr hk hh]
  refine histAuV_mono_with γk.rlog γk _ _ rq Q _ (fun hm => ?_)
  exact hdrBindV_of_T T E.authMode γa hM γk.rlog tok hm

/-- **A member's admin reply gives the view's** (after an update: the member's committed prefix converted to
the requested one, `srvReqLogLb_of_rlogLb`, at the member's `srvRaftLogInv`), under the hypotheses of
`authHistAuT_of_V` and the start's index bound `hc` (the KV start at or below raft's, `kvRaftOfOn_eqv`'s). -/
theorem adminReplied_V (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (γa : auth.AuthNames) (γk : KVNames) (hM : E.authMode = .on γa) (hk : kvCongr ρ.kv γk)
    (hh : ρ.kv.hist = γk.hist) (hr : ρ.raft.raft.log = γk.rlog) (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0)
    (tok : Option GoString) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    (□ (T -∗ False) ∗ R1At γa γk.rlog ∗ srvRaftLogInv ρ.raft) ∗ v3rpc.adminReplied T E ρ tok rq Q ⊢
      |={⊤}=> adminRepliedV γk.rlog γk tok rq Q := by
  have hE0 : (↑srvRaftN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iintro ⟨⟨#HT, #HR, #Hinv⟩, H⟩
  iunfold v3rpc.adminReplied at H
  icases H with ⟨%hm, %rq', %L, %Hp, #HL, -, #Hq, #Hb⟩
  obtain ⟨rfl, hd⟩ := Hp
  imod srvReqLogLb_of_rlogLb ρ.raft ⊤ hE0 L $$ Hinv HL with ⟨%L₀, #HL0, %Heq⟩
  have hf : kvFold ρ.kv L = kvFold γk L₀ :=
    (kvRaftOfOn_eqv ρ.raft ρ.kv.c0 ρ.kv.ch0 _ L L₀ Heq hc).trans (kvFold_kvCongr hk L₀)
  have hs : admStates ρ.kv L = admStates γk L₀ :=
    (admStates_eqv ρ.raft ρ.kv L L₀ Heq hc).trans (admStates_kvCongr hk L₀)
  imodintro
  unfold adminRepliedV
  iexists hm, L₀
  isplitr
  · ipureintro; exact adminDoneM_transfer ρ.kv γk _ L L₀ hf hd
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
  isplitr
  · iapply (adminQh_transfer ρ.kv γk rq Q hm L L₀ hf hs hh) $$ Hq
  iapply (hdrBindV_of_T T E.authMode γa hM γk.rlog tok hm)
  isplitl []
  · iframe HT HR
  iexact Hb

/-! ## Client side: the view's facts give `authd`'s -/

/-- **A header bound at the view is the principal's user or the empty one**, for an attempt whose token the
client knows (`tokAttV`: bound to the principal `P`'s user) and a context sending no issued
token (`outTokOk`). -/
theorem userOk_of_bindV (γl : GName) (P : Option GoString)
    (om : GrpcMd) (ho : outTokOk P om) (tok : Option GoString) (hm : apply.HeaderModel) :
    tokAttV (GF := GF) γl P om tok ∗ hdrBindV γl tok hm ⊢ (⌜userOk P hm.username⌝ : IProp GF) := by
  unfold tokAttV hdrBindV userTokP
  iintro ⟨Ha, (%h | ⟨%tk, %htk, Hb⟩)⟩
  · ipureintro; exact Or.inl h
  icases Ha with (⟨%t, %ht, %u, %hPu, #HL⟩ | %ht)
  · ihave %Hs := tokShape_of_tokLogD γl t u $$ HL
    rw [auth.tokShape_trimBearer t Hs, htk] at ht
    obtain rfl := Option.some.inj ht
    icases Hb with (%Hn | #Hb)
    · ihave %Hp := tokIdxPos_of_tokLogD γl tk u $$ HL
      exact absurd Hp Hn.2
    · ihave %Heq := tokLogD_agree γl tk hm.username u $$ [Hb HL]
      · iframe Hb HL
      ipureintro; right; rw [Heq]; exact hPu
  · rw [htk] at ht
    obtain ⟨-, hns⟩ := mdTokenOf_outTokOk P om ho tk ht.symm
    icases Hb with (%Hn | #Hb)
    · exact absurd Hn.1 hns
    · ihave %Hs := tokShape_of_tokLogD γl tk hm.username $$ Hb
      exact absurd Hs hns

/-- **The client's history update meets the view's**, at an attempt whose token the client knows: the
client's update (`authd`'s premise, told `userOk P`) is one told the view's binding. -/
theorem histAuV_of_D (γR : ServerRaftNames) (γk : KVNames) (hr : γR.raft.log = γk.rlog)
    (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om)
    (tok : Option GoString) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    tokAttV γk.rlog P om tok ∗ histAu γR γk (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ⊢
      histAuV γk.rlog γk (hdrBindV γk.rlog tok) rq Q := by
  rw [histAu_eq_V, hr]
  exact histAuV_mono_with γk.rlog γk _ _ rq Q _ (fun hm => userOk_of_bindV γk.rlog P om ho tok hm)

/-- **The view's admin reply gives `authd`'s** (`adminRepliedD`), at the member `mid` that served the call. -/
theorem adminRepliedD_of_V [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (mid : w64) (tok : Option GoString) (rq : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) :
    servedBy eps Γ mid ∗ tokAttV Γ.kv.rlog P om tok ∗ adminRepliedV Γ.kv.rlog Γ.kv tok rq Q ⊢
      adminRepliedD eps Γ γR P rq Q := by
  rw [adminRepliedD_eq eps Γ γR P rq Q true rfl]
  unfold adminRepliedV
  iintro ⟨Hs, #Ha, %hm, %L, %Hd, #HL, #Hq, #Hb⟩
  ihave %Hu := userOk_of_bindV Γ.kv.rlog P om ho tok hm $$ [Ha Hb]
  · iframe Ha Hb
  iexists mid, hm, apply.withHeader rq hm, L
  iframe Hs Hq
  isplitr
  · ipureintro; exact ⟨irrWireOf_of_eq _ _ rfl, Hd, Hu⟩
  unfold srvReqLogLb; rw [hr]; iexact HL

/-- `adminRepliedD_of_V` for `UserAdd`'s reply. -/
theorem userAddRepliedD_of_V [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (mid : w64) (tok : Option GoString) (name : GoString)
    (Q : List auth.AuthState → IProp GF) :
    servedBy eps Γ mid ∗ tokAttV Γ.kv.rlog P om tok ∗ userAddRepliedV Γ.kv.rlog Γ.kv tok name Q ⊢
      ∃ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
        adminRepliedD eps Γ γR P (irrUserAdd um) Q := by
  unfold userAddRepliedV
  iintro ⟨Hs, #Ha, %um, %Hum, #Hr⟩
  iexists um
  isplitr
  · ipureintro; exact Hum
  iapply (adminRepliedD_of_V eps Γ γR hr P om ho mid tok (irrUserAdd um) Q) $$ [Hs Ha Hr]
  iframe Hs Ha Hr

end defs

end authon
end etcd_dist
end EtcdGrove
end Perennial
