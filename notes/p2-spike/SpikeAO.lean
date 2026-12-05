/- #84 part 2 spike AO0 (2026-12-05): R1 (a log-level token binding) and the auth-on `Put` entry, both
directions. Not part of the build; `notes/p2-AO.md`, "AO0 findings". -/
import Proof.go_etcd_io.etcd.client.v3.KVServiceV
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthViewDist
import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVCongrOn

set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial
namespace EtcdGrove
namespace spikeAO

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open client etcd_dist etcd_dist.authd

/-! ## (a) R1: the token's binding at the log -/

/-- Entry `m` of the requested log is an `Authenticate` of `am` (`kvEntryOn`'s decoding). -/
def authnEntry [GooseExts] (m : EntryModel) (am : apply.AuthenticateModel) : Prop :=
  m.typ = W32 0 ∧ m.data ≠ [] ∧ ∃ rq, apply.irrDecode m.data = some rq ∧ rq.authenticate = some am

/-- The index every member's apply gives entry `m`'s token, **if** the consistent index the
`Authenticate` apply reads is the previous entry's (Go: `applyEntryNormal`'s deferred
`SetConsistentIndex`, `server.go:1975-1983`, and the hook `server.go:2483-2489`; the model's apply
state only bounds it, `stOk`: `eff ≤ ciEff ≤ p`). -/
def tokIdxOf (m : EntryModel) : w64 := W64 (uint.Z m.index - 1)

/-- Indices strictly increasing along a requested log, none `0` (what `srvIdxOkW` gives of raft's). -/
def idxStrict (L : List EntryModel) : Prop :=
  (∀ m ∈ L, 1 ≤ uint.Z m.index) ∧
    ∀ (i j : Nat) (m m' : EntryModel), L[i]? = some m → L[j]? = some m' → i < j →
      uint.Z m.index < uint.Z m'.index

section ghost
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- **The token `t` is `u`'s by the log** (persistent): a requested prefix `L` of the log `γl` has an
`Authenticate` of `u` whose prefix and entry index make `t`. Over the cluster's names only. -/
def tokLogD (γl : GName) (t u : GoString) : IProp GF :=
  iprop(∃ (L : List EntryModel) (i : Nat) (m : EntryModel) (am : apply.AuthenticateModel),
    monoListLbOwn γl L ∗
    ⌜idxStrict L ∧ L[i]? = some m ∧ authnEntry m am ∧ am.name = u ∧ auth.tokShape t ∧
      t = auth.simpleTok am.simpleToken (tokIdxOf m)⌝)

instance tokLogD_persistent (γl : GName) (t u : GoString) :
    Persistent (tokLogD (GF := GF) γl t u) := by
  unfold tokLogD; infer_instance

theorem idxStrict_inj (L : List EntryModel) (h : idxStrict L) (i j : Nat) (m m' : EntryModel)
    (hi : L[i]? = some m) (hj : L[j]? = some m') (he : uint.Z m.index = uint.Z m'.index) :
    i = j := by
  rcases Nat.lt_trichotomy i j with hl | rfl | hl
  · have := h.2 i j m m' hi hj hl; omega
  · rfl
  · have := h.2 j i m' m hj hi hl; omega

theorem tokIdxOf_inj (m m' : EntryModel) (h1 : 1 ≤ uint.Z m.index) (h2 : 1 ≤ uint.Z m'.index)
    (h : tokIdxOf m = tokIdxOf m') : uint.Z m.index = uint.Z m'.index := by
  unfold tokIdxOf at h
  have := congrArg (fun x : w64 => uint.Z x) h
  word

/-- **Two members agree on a token's user** (the law the entries need, `notes/p2-AO.md` R1): two
bindings of `t` at the log name the same user. Pure over the log: the token's index is the entry's,
the entry is the one at that index of the longer of two comparable prefixes. -/
theorem tokLogD_agree (γl : GName) (t u u' : GoString) :
    tokLogD (GF := GF) γl t u ∗ tokLogD γl t u' ⊢ ⌜u = u'⌝ := by
  unfold tokLogD
  iintro ⟨⟨%L, %i, %m, %am, #HL, %H⟩, ⟨%L', %i', %m', %am', #HL', %H'⟩⟩
  ihave %Hc := mono_list_lb_valid γl L L' $$ HL HL'
  ipureintro
  obtain ⟨hs, hi, ham, hu, -, ht⟩ := H
  obtain ⟨hs', hi', ham', hu', -, ht'⟩ := H'
  have hidx : tokIdxOf m = tokIdxOf m' :=
    auth.simpleTok_idx_inj _ _ _ _ (ht.symm.trans ht')
  have hm1 : 1 ≤ uint.Z m.index := hs.1 m (List.mem_of_getElem? hi)
  have hm1' : 1 ≤ uint.Z m'.index := hs'.1 m' (List.mem_of_getElem? hi')
  have heq := tokIdxOf_inj m m' hm1 hm1' hidx
  -- both entries in the longer prefix, at their own positions: the same position, the same entry
  have key : ∀ (A B : List EntryModel) (j j' : Nat) (e e' : EntryModel), idxStrict B → A <+: B →
      A[j]? = some e → B[j']? = some e' → uint.Z e.index = uint.Z e'.index → e = e' := by
    intro A B j j' e e' hB hp hj hj' he
    have hjB := prefix_getElem? hp hj
    have := idxStrict_inj B hB j j' e e' hjB hj' he
    subst this
    rw [hjB] at hj'
    exact Option.some.inj hj'
  have hmm : m = m' := by
    rcases Hc with hp | hp
    · exact key L L' i i' m m' hs' hp hi hi' heq
    · exact (key L' L i' i m' m hs hp hi' hi heq.symm).symm
  subst hmm
  obtain ⟨-, -, rq, hd, ha⟩ := ham
  obtain ⟨-, -, rq', hd', ha'⟩ := ham'
  rw [hd] at hd'
  obtain rfl := Option.some.inj hd'
  rw [ha] at ha'
  obtain rfl := Option.some.inj ha'
  rw [← hu, ← hu']

/-- **R1's member fact**, the target: every token a member tied to the view issued is bound at the
log. Not provable from today's invariants (`notes/p2-AO.md`, "AO0 findings"): `auth.tokAuth` keeps,
per token, its element, its spent right and its shape, and no fact relates it to an entry; and the
token's index is `ciEff γ st.k`, which `stOk` only bounds (`eff ≤ ciEff ≤ p`). -/
def R1goal (γa : auth.AuthNames) (γl : GName) : Prop :=
  ∀ t u : GoString, auth.tokIssued (GF := GF) γa t u ⊢ tokLogD γl t u

end ghost

/-! ## (b) The auth-on `Put` entry -/

section put
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- A header's user at the view: the empty user, or the one the token `tok` is bound to by `B`
(`hdrBoundT` at `T := False`, its token binding a parameter: `tokLogD Γ.kv.rlog` for the entries). -/
def hdrBoundV (B : GoString → GoString → IProp GF) (tok : Option GoString)
    (hm : apply.HeaderModel) : IProp GF :=
  iprop(⌜hm.username = (zeroValDef : GoString)⌝ ∨ ∃ token : GoString, ⌜tok = some token⌝ ∗ B token hm.username)

/-- `putStOkV` without the revision's lower bound (the auth-on member gives none: `KVServiceV.lean`). -/
def putStOkVOn (o : OpFull) (Q : KVState → IProp GF) (m : PutRespM) : IProp GF :=
  iprop(∃ σ : KVState, Q σ ∗ ⌜m.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧
    m.prev = (if o.base.prevKV then (σ.store.lookup o.key).map (KVRec.toKv o.key) else none) ∧
    kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧ kvLogOk (kvOpStep (.put o) σ)⌝)

/-- The reply's grant at the view: the member's `writeGrantOn` without its publication (`pubAfterM`,
member-private). -/
def writeGrantVOn (B : GoString → GoString → IProp GF) (γk : KVNames) (tok : Option GoString)
    (rq : apply.IRRModel) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel),
    ⌜grantedAt γk (apply.withHeader rq hm) L⌝ ∗ hdrBoundV B tok hm)

/-- **The auth-on `Put` entry of `(Γ, mid)`** (draft): `etcdPutSpecOnW`'s text at the view's names, `T :=
False`, the header bound by `B`. -/
def etcdPutSpecVOn (B : GoString → GoString → IProp GF) (Γ : DistView) :
    GrpcMd → OpFull → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : KVState → IProp GF, ⌜o.leaseID = W64 0 ∨ Γ.kv.lm = .revocable⌝ ∗
      (∃ L₀ : List EntryModel, monoListLbOwn Γ.kv.rlog L₀ ∗
        kvAu1G Γ.kv (kvOpStep (.put o)) (writeGrantG Γ.kv (hdrBoundV B (auth.mdTokenOf md)) (irrPut o) L₀) Q) ∗
      ∀ m : PutRespM, putStOkVOn o Q m -∗ writeGrantVOn B Γ.kv (auth.mdTokenOf md) (irrPut o) -∗ Φ m)

/-- The member's header binding gives the view's, given no TLS identity and the member fact `hB`. -/
theorem hdrBoundV_of_T (T : IProp GF) (γa : auth.AuthNames) (B : GoString → GoString → IProp GF)
    (tok : Option GoString) (hm : apply.HeaderModel) :
    (□ (T -∗ False) ∗ □ (∀ t u, auth.tokIssued γa t u -∗ B t u)) ∗ v3rpc.hdrBoundT T (.on γa) tok hm ⊢
      hdrBoundV B tok hm := by
  unfold v3rpc.hdrBoundT hdrBoundV
  iintro ⟨⟨#HT, #HB⟩, (%h | (⟨%tk, %ht, Hk⟩ | HTt))⟩
  · ileft; ipureintro; exact h
  · iright
    iexists tk
    isplitl []
    · ipureintro; exact ht
    iapply HB
    simp only [auth.tokOk]
    iexact Hk
  · iexfalso; iapply HT $$ HTt

/-- `putReplied` gives `putStOkVOn` (`putAns_st`'s argument, the revision bound left out). -/
theorem putReplied_stOn (hrb : receiptBound GF ≤ 2 ^ 62) (E : apply.AEnv GF) (γr : ReadNames)
    (F : mvcc.Log) (o : OpFull) (Q : KVState → IProp GF) (cid mid : w64) (m : PutRespM) :
    putReplied E γr F o Q cid mid m ⊢ putStOkVOn o Q m := by
  unfold putStOkVOn
  iintro H
  iunfold putReplied at H
  icases H with ⟨%hm, %y, %y', %l, %skip, %Hp, #Hc, -, -, %Hk, ⟨%lt, -, HQ⟩⟩
  ihave %Hl0 := srvLogCert_logOk _ _ hrb $$ Hc
  have Hl := And.intro Hl0.1 (And.intro Hl0.2.1 (And.intro Hl0.2.2 Hk))
  obtain ⟨hst, hrev, -, -, hprev, -, hlen, hb⟩ := Hp
  have hne : y.log ≠ [] := by intro he; rw [he] at hlen; simp at hlen
  iexists kvStateOf y.log lt
  iframe HQ
  ipureintro
  refine ⟨?_, ?_, ?_, kvLogOk_of_step hst hlen Hl, ?_⟩
  · rw [hrev, kvStateOf_rev_succ _ hlen]
  · rw [hprev, ← findKey_kvs, ← kvStateOf_kvs]; rfl
  · unfold kvRevFits; rw [kvStateOf_rev]; omega
  · have hlog := kvs_put_applied_log o hm y y' l skip hst
    simp only [kvOpStep]
    split
    · exact kvLogOk_of_step hst hlen Hl
    split
    · exact kvLogOk_of_step hst hlen Hl
    · rw [kvStateOf_kvs]
      refine kvLogOk_commit _ ?_ hne Hl
      rw [hlog, mvcc.commitLog, if_neg (List.cons_ne_nil _ _)]
      exact List.prefix_refl _

/-- **Server side: a caller of the entry meets the member's `etcdPutSpecOnW`** (after an update), for
a member whose auth names are the view's (`hM`), whose KV names are congruent to the view's with its auth history (`hk`, `hh`: `KVCongrOn`'s
lemmas), whose requested log is the view's (`hr`), with no TLS
identity (`□ (T -∗ False)`, `memberUpOn`'s) and the member fact `hB` (R1, at `B := tokLogD`). -/
theorem etcdPutSpecVOn_M (hrb : receiptBound GF ≤ 2 ^ 62) (T : IProp GF) [Persistent T]
    (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) (Γ : DistView)
    (B : GoString → GoString → IProp GF)
    (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md o Φ Ψe, (□ (T -∗ False) ∗ □ (∀ t u, auth.tokIssued (Γ.au mid) t u -∗ B t u)) ∗
        etcdPutSpecVOn B Γ md o Φ Ψe ⊢ |==> etcdPutSpecOnW T E ρ cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  have hG : ∀ (L₀ : List EntryModel) (σ : KVState),
      (□ (T -∗ False) ∗ □ (∀ t u, auth.tokIssued (Γ.au mid) t u -∗ B t u) : IProp GF) ∗
        v3rpc.opGrantT T E ρ (auth.mdTokenOf md) (.put o) L₀ σ ⊢
        writeGrantG Γ.kv (hdrBoundV B (auth.mdTokenOf md)) (irrPut o) L₀ σ := by
    intro L₀ σ
    simp only [v3rpc.opGrantT]
    rw [writeGrantG_kvCongr hk hh]
    refine writeGrantG_mono_with Γ.kv _ _ (irrPut o) L₀ σ _ (fun hm => ?_)
    rw [hM]
    exact hdrBoundV_of_T T (Γ.au mid) B (auth.mdTokenOf md) hm
  unfold etcdPutSpecVOn etcdPutSpecOnW
  iintro ⟨#HP, #HΨe, %Q, %Hl, ⟨%L₀, #HL0, Hau⟩, Hk⟩
  imod (srvStart_free (GF := GF) E ρ.rd) with ⟨-, #HF⟩
  imodintro
  isplitr
  · iexact HΨe
  iexists []
  isplitr
  · iexact HF
  iexists Q
  isplitr
  · ipureintro; rw [hk.2.2.2.2.2.2.2.2.2.1]; exact Hl
  isplitl [Hau]
  · unfold v3rpc.kvOpAuOn
    iexists L₀
    isplitr
    · unfold srvReqLogLb; rw [hr]; iexact HL0
    rw [kvAu1G_kvCongr hk]
    iapply (kvAu1G_mono_with Γ.kv _ _ _ Q _ (hG L₀)) $$ [HP Hau]
    iframe HP Hau
  iintro %m Hm Hg
  ihave Hs := putReplied_stOn hrb _ _ _ _ _ _ _ _ $$ Hm
  unfold v3rpc.writeGrantOn
  icases Hg with ⟨%hm, %L, %Hgr, Hb, -⟩
  ihave Hb' := hdrBoundV_of_T T (Γ.au mid) B (auth.mdTokenOf md) hm $$ [HP Hb]
  · rw [← hM]; iframe HP Hb
  iapply Hk $$ Hs
  unfold writeGrantVOn
  iexists hm, L
  isplitr
  · ipureintro; exact (grantedAt_kvCongr hk _ _).1 Hgr
  iexact Hb'

/-- **Client side, the principal's step**: a header bound at the view, on an attempt whose token is one
of the client's (`attemptTokOk conn (B · cfgUser)`'s first case, its `"Bearer "` trim undone by the
shape) or the context's own with no metadata (`om = none`), is the principal's user or the empty
one: `writeCheckedD`'s `userOk`. Needs `B`'s agreement (`tokLogD_agree`) and shape. -/
theorem userOk_of_attempt (B : GoString → GoString → IProp GF) (user : GoString)
    (hag : ∀ t u u', B t u ∗ B t u' ⊢ ⌜u = u'⌝) (hsh : ∀ t u, B t u ⊢ ⌜auth.tokShape t⌝)
    (tok : Option GoString) (hm : apply.HeaderModel) :
    hdrBoundV B tok hm ∗
      ((∃ t, ⌜tok = some (strings.trimPrefix t go!"Bearer ")⌝ ∗ □ B t user) ∨
        ⌜tok = auth.mdTokenOf (metadata.mdNorm none)⌝) ⊢
      ⌜userOk (some user) hm.username⌝ := by
  unfold hdrBoundV userOk
  iintro ⟨(%h | ⟨%tk, %htk, Hb⟩), Ha⟩
  · ipureintro; exact Or.inl h
  icases Ha with (⟨%t, %ht, #HP⟩ | %ht)
  · ihave %Hs := hsh t user $$ HP
    rw [auth.tokShape_trimBearer t Hs, htk] at ht
    obtain rfl := Option.some.inj ht
    ihave %Heq := hag tk hm.username user $$ [Hb HP]
    · iframe Hb HP
    ipureintro; exact Or.inr (congrArg some Heq.symm)
  · rw [htk] at ht
    exact absurd ht (by intro h; cases h)

end put

end spikeAO
end EtcdGrove
end Perennial
