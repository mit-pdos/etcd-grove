/-
**The lease timing's server-side ghost** (lease timing stage B, step 3, #90; `notes/lease-stage-b.md` §1.3, §3, §4,
and "r28-srv" for where this file departs from them). Lean-first (no Rocq counterpart). Defs tier, **no users yet**:
nothing an existing spec reaches names anything here, so no fingerprint moves until step 4 wires it in.

- **Names.** `KVNames.lt : LeaseTimeNames` (`InvRequest.lean`: the promotion records `pr`, the registrations `rg`,
  the epoch owners `eo`, the grant stamps `gs`, the handover bound `D` and the cluster's minimum TTL `mt`; S3 of the
  promise ghost, 2026-12-10, ruling R1: until then a bundle `LeaseTimeK` of the KV names, these names and the two
  constants, which every definition here took as `Γ`; now they take the KV names `γk`).
- **The promises' lists** (`γk.lp`, per lease id): append-only lists of events `PEv`, a promise `(false, c, X)` (lease
  `id` valid until real time `X`, made under claim `c`) or a **close** `(true, c, τn)` (every promise under a claim
  `≤ c` is at most `τn`, which real time has reached). Every lower bound handed out carries `pevOk` (no promise above
  a close it is under), which is what makes `promisesPastUpTo` and the expiry evidence wand-free (r28-srv (1)).
- **The promotion records** (`promoInvK`, `promoRecK`, `stampOkK`, `stampOkK_rec`, `stampOkK_mono`): (iii)'s
  `τ ≤ τs`.
- **The promises' invariant** (`promiseInvK`, `promiseOkK`, `ttlK`, `closeOkK`) and its two mints: a promise
  (`promiseK_mint`) and a close (`closedK_mint`), one append (`pev_append`).
- **The server's `W`/`Wp`/`Wg`** (`srvW`, `srvWp`, `srvWg`), the payloads the lessor's `Promote`/`Grant` take.
- **The server-side mints**: `promiseOkK_renew` (§3's `renewMint`), `promiseOkK_grant` (§3's `grantMint`).
- **The close's construction** (`closeOkK_of_seal`: §4's three cases, the lessor's facts as hypotheses).
- **The commit**: `promiseClaim.law` (an `abbrev … .law : Prop`, CLAUDE.md "a proof takes a linked lemma as a law")
  and `expiryEvK_of_commit` (#90 pg47, S8a: over `validUntilK`/`expiryEvK` themselves, the swap made; until then
  over parallel forms `validUntilKP`/`expiryEvKP`, now deleted).
  (#90 s23) Every promise carries its witness (W), `promiseWitK` (a committed prefix of the promise's claim where the
  lease is live, its grant ids distinct), in `promiseOkK` and `validUntilUnderK`, so the law holds by definition
  (`promiseClaim_law_holds`, `Ok` the grant ids' `Nodup`); `srvWp`/`srvWg` carry the epoch's owner (`eo`) and the
  `Nodup`, and `closeOkK_of_seal`'s no-older-promise arm is stated over the witness.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTimeInv
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

theorem promoN_sub_promise : (↑promoN : CoPset) ⊆ (⊤ : CoPset) \ ↑promiseN := by
  intro x hx
  exact CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, fun hp =>
    ndot_ne_disjoint nroot (show "lease_promo" ≠ "lease_promise" by decide) x ⟨hx, hp⟩⟩

/-! ### The promises' events -/

theorem pevOk_prefix {ps ps' : List PEv} (h : ps' <+: ps) (hok : pevOk ps) : pevOk ps' :=
  fun c c' τ X h1 h2 hc => hok c c' τ X (h.subset h1) (h.subset h2) hc

theorem pevOk_singleton (p : PEv) : pevOk [p] := by
  intro c c' τ X h1 h2 _
  rw [List.mem_singleton] at h1 h2
  rw [← h2] at h1
  cases h1

/-- `p` is a close and `q` a promise under it: `q` is at most it. -/
def pevRel (p q : PEv) : Prop :=
  p.1 = true → q.1 = false → uint.Z q.2.1 ≤ uint.Z p.2.1 → q.2.2 ≤ p.2.2

theorem pevOk_snoc {ps : List PEv} {p : PEv} (hok : pevOk ps)
    (hr : ∀ q ∈ ps, pevRel p q ∧ pevRel q p) : pevOk (ps ++ [p]) := by
  intro c c' τ X h1 h2 hc
  rw [List.mem_append, List.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hok c c' τ X h1 h2 hc
  · subst h2; exact (hr _ h1).2 rfl rfl hc
  · subst h1; exact (hr _ h2).1 rfl rfl hc
  · rw [← h2] at h1; cases h1

section srv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ### The client-facing promise vocabulary

(#90 pg47, S8a) `validUntilUnderK` and `validUntilK` (`∃ c, validUntilUnderK γk id c X`, the swap) are in
`InvRequest.lean`, beside `expiryEvK`.

(#90 S9, pg82's T1) `promisesPastUpTo` is in `InvRequest.lean`, beside `revokeEvOwn`, which carries it. -/

/-- **Lease `id`'s promises under a claim `≤ c` are closed at `τn`** (persistent), which real time has reached. -/
def closedK (γk : KVNames) (id c : w64) (τn : Rat) : IProp GF :=
  iprop(realTimeLbK γk τn ∗ ∃ (γp : GName) (ps : List PEv), id ↪[γk.lp]□ γp ∗ monoListLbOwn γp ps ∗
    ⌜(true, c, τn) ∈ ps ∧ pevOk ps⌝)

instance closedK_persistent (γk : KVNames) (id c : w64) (τn : Rat) :
    Persistent (closedK (GF := GF) γk id c τn) := by
  unfold closedK; infer_instance

theorem realTimeLbK_le (γk : KVNames) {X τ : Rat} (h : X ≤ τ) :
    realTimeLbK (GF := GF) γk τ ⊢ realTimeLbK γk X := by
  iintro Ht
  iunfold realTimeLbK at Ht
  iunfold realTimeLbK
  icases Ht with ⟨%n, Hn, %hn⟩
  iexists n
  iframe Hn
  ipureintro
  exact Rat.le_trans h hn

/-- **A close makes the promises it covers past** (no update: the two lower bounds are ordered, and the longer
carries `pevOk`). -/
theorem promisesPastUpTo_of_closed (γk : KVNames) (id c : w64) (τn : Rat) :
    closedK (GF := GF) γk id c τn ⊢ promisesPastUpTo γk id c := by
  iintro #Hc
  iunfold promisesPastUpTo
  imodintro
  iintro %c' %X %hc' #Hv
  iunfold closedK at Hc
  icases Hc with ⟨#Ht, %γp, %ps, #He, #Hl, %hps⟩
  iunfold validUntilUnderK at Hv
  icases Hv with ⟨⟨%γp', %ps', #He', #Hl', %hps'⟩, -⟩
  ihave %Hγ := ghostMapElem_agree id γk.lp DFrac.discard DFrac.discard γp γp' $$ He He'
  subst Hγ
  ihave %Hpre := mono_list_lb_valid γp ps ps' $$ Hl Hl'
  have hle : X ≤ τn := by
    rcases Hpre with h | h
    · exact hps'.2 c c' τn X (h.subset hps.1) hps'.1 hc'
    · exact hps.2 c c' τn X hps.1 (h.subset hps'.1) hc'
  iapply (realTimeLbK_le γk hle)
  iexact Ht

/-! ### The commit: from the proposal's half to the expiry evidence -/

end srv

/-! The commit's half of the expiry evidence: no lessor assumption (`KVPropOff` uses it at the server's variables). -/
section srvK
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **§10's recording law** (the ledger of 2026-12-08, (a)): a promise under the claim `c` is witnessed by a
committed prefix `P` (a lower bound of the requested log) whose latest claim is `c` and at which the lease is live,
with the log facts `Ok P` the witness carries (step 4 fixes `Ok`: the prefix's grant ids distinct, from
`kvGrantIds`; r28-srv (4)). A law, proved in step 4 from `promiseInvK` (the witness of `srvW`). -/
abbrev promiseClaim.law (γk : KVNames) (Ok : List EntryModel → Prop) : Prop :=
  ⊢ (□ ∀ (id c : w64) (X : Rat), validUntilUnderK (GF := GF) γk id c X -∗
      ∃ P : List EntryModel, monoListLbOwn γk.rlog P ∗
        ⌜kvClaim γk P = c ∧ id ∈ (kvLeases γk P).ids ∧ Ok P⌝ : IProp GF)

/-- **§10's recording law holds** (#90 s23): every promise carries its witness (`promiseWitK`), with `Ok` the prefix's
distinct grant ids. -/
theorem promiseClaim_law_holds (γk : KVNames) :
    promiseClaim.law (GF := GF) γk (fun P => (logRevGrantIds γk.lm P).Nodup) := by
  iintro !> %id %c %X #Hv
  iunfold validUntilUnderK at Hv
  icases Hv with ⟨-, #Hw⟩
  iunfold promiseWitK at Hw
  iexact Hw

/-- **The claim-aware commit finishes the expiry evidence** (the ledger of 2026-12-08): the revocation `e` of `id`
commits after the prefix `L₀` at its claim `c` (`kvClaim γk L₀ = c`, the step not skipped). A promise under a claim
`≤ c` is past by the proposal's half; one under a later claim `c'` is witnessed (`promiseClaim.law`) at a prefix `P`
with claim `c'` and `id` live: `P` is not within `L₀` (the claims there are `≤ c`, `hmono`), so it extends
`L₀ ++ [e]`, where `id` is gone for good (`hgone`, a log fact of step 4: `e` revokes `id`, which is never granted
again). -/
theorem expiryEvK_of_commit (γk : KVNames) (Ok : List EntryModel → Prop) (id c : w64) (L₀ : List EntryModel)
    (e : EntryModel) (hpc : promiseClaim.law (GF := GF) γk Ok) (_hc : kvClaim γk L₀ = c)
    (hmono : ∀ P, P <+: L₀ → uint.Z (kvClaim γk P) ≤ uint.Z c)
    (hgone : ∀ P, L₀ ++ [e] <+: P → Ok P → id ∉ (kvLeases γk P).ids) :
    monoListLbOwn (GF := GF) γk.rlog (L₀ ++ [e]) ∗ (⌜lease.xS3⌝ -∗ promisesPastUpTo γk id c) ⊢ expiryEvK γk id := by
  iintro ⟨#Hlb, Hp⟩
  iunfold expiryEvK
  by_cases hS : lease.xS3
  case neg =>
    iclear Hp
    imodintro
    iintro %hS'
    exact absurd hS' hS
  ihave #Hp := Hp $$ %hS
  imodintro
  iintro %- %X #Hv
  iunfold validUntilK at Hv
  icases Hv with ⟨%c', #Hv⟩
  by_cases hle : uint.Z c' ≤ uint.Z c
  · iunfold promisesPastUpTo at Hp
    iapply Hp $$ %c' %X %hle Hv
  · ihave #Hlaw := hpc
    ihave Hw := Hlaw $$ %id %c' %X Hv
    icases Hw with ⟨%P, #HP, %hP⟩
    ihave %Hpre := mono_list_lb_valid γk.rlog (L₀ ++ [e]) P $$ Hlb HP
    exfalso
    rcases Hpre with h | h
    · exact hgone P h hP.2.2 hP.2.1
    · rcases List.prefix_concat_iff.1 h with h | h
      · subst h; exact hgone _ List.prefix_rfl hP.2.2 hP.2.1
      · exact hle (hP.1 ▸ hmono P h)

end srvK

section srv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-! ### The promotion records (§1.3) -/

theorem stampOkK_mono (γk : KVNames) {k k' : w64} (τ : Rat) (h : uint.Z k ≤ uint.Z k') :
    stampOkK (GF := GF) γk k τ ⊢ stampOkK γk k' τ := by
  iintro Hs
  iunfold stampOkK at Hs
  iunfold stampOkK
  icases Hs with ⟨%i, %S, Hi, %hS⟩
  iexists i, S
  iframe Hi
  ipureintro
  exact fun c hc => Int.le_trans (hS c hc) h

/-- **(iii)'s `τ ≤ τs`** (§1.3): a registration validated for `k` precedes every record of a later claim. -/
theorem stampOkK_rec (γk : KVNames) (γs : ServerRaftNames) (E : CoPset) (hE : ↑promoN ⊆ E) (k c : w64) (τ τp : Rat) (γl : GName)
    (hkc : uint.Z k < uint.Z c) :
    ⊢ inv promoN (promoInvK (GF := GF) γk γs) -∗ stampOkK γk k τ -∗ promoRecK γk c τp γl -∗ |={E}=> ⌜τ ≤ τp⌝ := by
  iintro #Hinv #Hs #Hr
  iinv Hinv with Hi Hclose
  all_goals (try exact hE)
  iunfold promoInvK at Hi
  icases Hi with ⟨%R, %G, >HR, >HG, Hm, Hg, >%hinv⟩
  iunfold promoRecK at Hr
  ihave %HRc := ghost_map_lookup $$ HR Hr
  iunfold stampOkK at Hs
  icases Hs with ⟨%i, %S, #Hi, %hS⟩
  ihave %HGi := mono_list_auth_idx_lookup γk.lt.rg 1 G i ((τ, S) : Rat × List w64) $$ HG Hi
  imod Hclose $$ [HR HG Hm Hg] with -
  · inext
    iunfold promoInvK
    iexists R, G
    iframe HR HG Hm Hg
    ipureintro
    exact hinv
  imodintro
  ipureintro
  have hmem : ((τ, S) : Rat × List w64) ∈ G := List.mem_of_getElem? HGi
  have hcS : c ∉ S := fun hc => absurd (hS c hc) (Int.not_le.2 hkc)
  exact hinv _ hmem c (τp, γl) HRc hcS

omit package_sem in
/-- (#90 pg27, S7b; design `notes/lease-promise-ghost-s78.md` §1.1 (b)) **A registration**: a reached real time `τ`
registered with the claims recorded so far (`S`, the records' domain); each listed claim committed (the prefix of
its record). No clock read: the reached time is `realTimeLbK γk τ`. -/
theorem register_mint (γk : KVNames) (γs : ServerRaftNames) (E : CoPset) (hE : ↑promoN ⊆ E) (τ : Rat) :
    ⊢ inv promoN (promoInvK (GF := GF) γk γs) -∗ realTimeLbK γk τ -∗
      |={E}=> ∃ (i : Nat) (S : List w64), monoListIdxOwn γk.lt.rg i ((τ, S) : Rat × List w64) ∗
        □ (∀ c : w64, ⌜c ∈ S⌝ -∗ ∃ P Pr : List EntryModel, monoListLbOwn γk.rlog Pr ∗ srvRLogLb γs P ∗
          ⌜srvEqv γs P Pr ∧ kvClaim γk P = c⌝) := by
  iintro #Hinv #Hτ
  iinv Hinv with Hi Hclose
  all_goals (try exact hE)
  iunfold promoInvK at Hi
  icases Hi with ⟨%R, %G, >HR, >HG, Hm, Hg, >%hinv⟩
  haveI : Timeless (PROP := IProp GF) ([∗map] c ↦ r ∈ R, iprop(realTimeLbK γk r.1 ∗
      uint.nat c ↪[γk.lt.eo]□ (some r.2 : Option GName) ∗
      ∃ P Pr : List EntryModel, monoListLbOwn γk.rlog Pr ∗ srvRLogLb γs P ∗ ⌜srvEqv γs P Pr ∧ kvClaim γk P = c⌝)) :=
    BigSepM.bigSepM_timeless (fun _ => by unfold realTimeLbK realTimeLbG; infer_instance)
  haveI : Timeless (PROP := IProp GF) ([∗list] g ∈ G, realTimeLbK γk g.1) :=
    BigSepL.bigSepL_timeless (fun _ => by unfold realTimeLbK realTimeLbG; infer_instance)
  imod Hm with #Hm
  imod Hg with Hg
  imod (monoListAuthOwn_update_app (GF := GF) (γ := γk.lt.rg) [((τ, R.toList.map Prod.fst) : Rat × List w64)])
    $$ HG with ⟨HG, #Hlb⟩
  ihave #Hidx := monoListIdxOwn_get (GF := GF) (γ := γk.lt.rg) G.length
    ((τ, R.toList.map Prod.fst) : Rat × List w64) (by simp) $$ Hlb
  imod Hclose $$ [HR HG Hg] with -
  · inext
    iunfold promoInvK
    iexists R, (G ++ [((τ, R.toList.map Prod.fst) : Rat × List w64)])
    iframe HR HG Hm
    isplitl [Hg]
    · iapply (BigSepL.bigSepL_snoc).2
      iframe Hg Hτ
    ipureintro
    intro g hg c r hr hc
    rcases List.mem_append.1 hg with hg | hg
    · exact hinv g hg c r hr hc
    · rw [List.mem_singleton] at hg
      subst hg
      exact absurd (List.mem_map.2 ⟨(c, r), (GMap.mem_toList R c r).2 hr, rfl⟩) hc
  imodintro
  iexists G.length, (R.toList.map Prod.fst)
  iframe Hidx
  imodintro
  iintro %c %hc
  obtain ⟨⟨c', r⟩, hcr, rfl⟩ := List.mem_map.1 hc
  have hr : R !! c' = some r := (GMap.mem_toList R c' r).1 hcr
  ihave Hc := BigSepM.bigSepM_lookup hr $$ Hm
  icases Hc with ⟨-, -, ⟨%P, %Pr, #HP, #HPc, %hP⟩⟩
  iexists P, Pr
  iframe HP HPc
  ipureintro
  exact hP

omit package_sem in
/-- (#90 pg71) The promotion records' namespace is outside the server's raft and the KV namespaces (a grant's commit
opens it with the KV invariant open). -/
theorem promoN_sub_kv : (↑promoN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN := by
  have h1 : (↑promoN : CoPset) ⊆ ⊤ \ ↑srvRaftN := mask_ndot_ne' nroot "lease_promo" "raft_commit" (by decide)
  have h2 : (↑promoN : CoPset) ⊆ ⊤ \ ↑kvN := mask_ndot_ne' nroot "lease_promo" "server_kv" (by decide)
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨h1 p hp, (Iris.Std.LawfulSet.mem_diff.1 (h2 p hp)).2⟩

omit package_sem in
theorem promoN_sub_main : (↑promoN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvMainN :=
  fun p hp => kvN_diff_main _ p (promoN_sub_kv p hp)

omit package_sem in
/-- (#90 pg71) **A registration's claims are at most the claim of the requested log** `A` (its authority held):
each listed claim is of a committed prefix `P` tied to a lower bound `Pr` of the requested log (`register_mint`'s
post), so a prefix of `A` (`kvClaim_eqv`, passed as `heqv`; `kvClaim_mono_prefix`). -/
theorem regs_le_claim (γk : KVNames) (γ : ServerRaftNames) (q : Qp) (A : List EntryModel) (hA : A.length < 2 ^ 64)
    (heqv : ∀ P Pr : List EntryModel, srvEqv γ P Pr → kvClaim γk P = kvClaim γk Pr)
    (hrl : γk.rlog = γ.raft.log) :
    ∀ S : List w64, monoListAuthOwn (GF := GF) γ.raft.log q A ⊢
      (□ ∀ c : w64, ⌜c ∈ S⌝ -∗ ∃ P Pr : List EntryModel, monoListLbOwn γk.rlog Pr ∗ srvRLogLb γ P ∗
        ⌜srvEqv γ P Pr ∧ kvClaim γk P = c⌝) -∗ ⌜∀ c ∈ S, uint.Z c ≤ uint.Z (kvClaim γk A)⌝
  | [] => by
    iintro - -
    ipureintro
    intro c hc
    exact absurd hc List.not_mem_nil
  | c :: S => by
    rw [hrl]
    iintro HA #H
    ihave ⟨%P, %Pr, #HPl, -, %hP⟩ := H $$ %c %(List.mem_cons_self ..)
    ihave %hv := mono_list_auth_lb_valid (GF := GF) γ.raft.log q A Pr $$ HA HPl
    ihave %ih := (regs_le_claim γk γ q A hA heqv hrl S) $$ HA []
    · rw [hrl]
      imodintro
      iintro %c' %hc'
      iapply H $$ %c' %(List.mem_cons_of_mem _ hc')
    ipureintro
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · rw [← hP.2, heqv P Pr hP.1]
      exact kvClaim_mono_prefix γk Pr A hv.2 hA
    · exact ih c' hc'

omit package_sem in
/-- (#90 pg71) **A grant entry leaves the claim** (only a `LeasePrimary` entry moves it). -/
theorem kvClaim_snoc_grant (γk : KVNames) (L : List EntryModel) (m : EntryModel) (id : w64)
    (h : entryRevGrantId γk.lm m = some id) : kvClaim γk (L ++ [m]) = kvClaim γk L := by
  rw [kvClaim_snoc]
  unfold entryRevGrantId at h
  by_cases ht : m.typ = W32 0
  · rw [if_pos ht] at h
    cases hd : apply.irrDecode m.data with
    | none => rw [hd] at h; cases h
    | some rq =>
      rw [hd] at h
      change rqRevGrantId γk.lm rq = some id at h
      have hk : apply.dispatchKind rq = .leaseGrant := by
        unfold rqRevGrantId at h
        split at h
        · rename_i hc; exact hc.2
        · cases h
      unfold claimStep
      split
      · rw [hd]
        dsimp only
        rw [if_neg (by rw [hk]; decide)]
      · rfl
  · rw [if_neg ht] at h; cases h

omit package_sem in
/-- (#90 pg99, T-pg99a) **A grant's id is not live at its claim's entry**: a prefix `Pc` comparable with the log
`L ++ [m]` that ends with `L`'s claim's entry (`lastIsClaim`, `Pc` shorter than `2^64`) is a prefix of `L` (a longer one
would hold `L` before its claim's entry, whose claim is one less: `kvClaim_mono_prefix`), where `id` was never granted
(`hfresh`), so not live (`hfr`, `kvLeases_grant_fresh`). -/
theorem grant_lastIsClaim_fresh (γk : KVNames) (L : List EntryModel) (m : EntryModel) (id : w64)
    (Pc : List EntryModel) (hrev : γk.lm = .revocable)
    (hfr : ∀ (P : List EntryModel) (x : w64), γk.lm = .revocable → x ∉ logRevGrantIds γk.lm P →
      x ∉ (kvLeases γk P).ids)
    (hfresh : id ∉ logRevGrantIds γk.lm L) (hc : Pc <+: L ++ [m] ∨ L ++ [m] <+: Pc)
    (hlen : Pc.length < 2 ^ 64) (hl : lastIsClaim γk Pc (uint.nat (kvClaim γk L))) :
    id ∉ (kvLeases γk Pc).ids := by
  have hLm : L <+: L ++ [m] := List.prefix_append _ _
  by_cases hle : Pc.length ≤ L.length
  · have hpL : Pc <+: L := by
      rcases hc with h | h
      · exact List.prefix_of_prefix_length_le h hLm hle
      · have := h.length_le
        simp only [List.length_append, List.length_singleton] at this
        omega
    apply hfr Pc id hrev
    intro hin
    apply hfresh
    obtain ⟨B, hB⟩ := hpL
    rw [← hB]
    unfold logRevGrantIds
    rw [List.filterMap_append]
    exact List.mem_append_left _ hin
  · exfalso
    have hLP : L <+: Pc := by
      rcases hc with h | h
      · exact List.prefix_of_prefix_length_le hLm h (by omega)
      · exact hLm.trans h
    obtain ⟨P', e, hPe, hq'⟩ := hl.2
    have hP'Pc : P' <+: Pc := by rw [hPe]; exact List.prefix_append _ _
    have hlenPc : Pc.length = P'.length + 1 := by rw [hPe]; simp
    have hLP' : L <+: P' := List.prefix_of_prefix_length_le hLP hP'Pc (by omega)
    have hm := kvClaim_mono_prefix γk L P' hLP' (by omega)
    simp only [uint.Z, uint.nat] at hm hq'
    omega

omit package_sem in
/-- (#90 S8c, pg67, pg69) **The commit of a grant's entry** at the KV invariant's two ghost-only conjuncts of the log
(`eoGsInvK_snocK`'s, with the grant's output): at a revocable grant of `id`, its stamp at the proposer's `τ0`
(`gsInvK_snoc`), `τ0` registered under the requested log's authority (`register_mint`, the registration's claims
at most the grant's claim: `regs_le_claim`), at a TTL the apply accepts the lease's witness and TTL at the log
through the entry (its table holds the lease, `hls`; a grant leaves the claim, `kvClaim_snoc_grant`), and the
grant-once token and (#90 D3) the revoke right left at `γg` (`kvRes_alloc`). `grantOutK` is `True` for any other
request. (#90 keepAliveOnce N) Given the evidence of the ids the entry adds to the revoked ones (`newRevokedOk`). -/
theorem eoGsInvK_snocK_grant (γk : KVNames) (γ : ServerRaftNames) (L : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (τ0 : Rat) (γg : GName) (E : CoPset) (hE : ↑promoN ⊆ E)
    (h : kvLogSmall γk L) (heqv : ∀ P Pr : List EntryModel, srvEqv γ P Pr → kvClaim γk P = kvClaim γk Pr)
    (hrl : γk.rlog = γ.raft.log) (hm : entryRevGrantId γk.lm m = rqRevGrantId γk.lm rq)
    (hnd : (logRevGrantIds γk.lm (L ++ [m])).Nodup)
    (hls : ∀ (id : w64) (g : apply.LeaseGrantModel), rqRevGrantId γk.lm rq = some id → rq.leaseGrant = some g →
      sint.Z g.ttl ≤ maxLeaseTTL → (id, g.ttl) ∈ kvLeases γk (L ++ [m]))
    (hfr : ∀ (P : List EntryModel) (x : w64), γk.lm = .revocable → x ∉ logRevGrantIds γk.lm P →
      x ∉ (kvLeases γk P).ids) :
    ⊢ newRevokedOk (GF := GF) γk L m -∗ inv promoN (promoInvK γk γ) -∗
      (⌜rqRevGrantId γk.lm rq ≠ none⌝ → realTimeLbK γk τ0) -∗
      srvRLog γ (L ++ [m]) -∗ eoInvK γk L -∗ gsInvK γk L ={E}=∗
      srvRLog γ (L ++ [m]) ∗ eoInvK γk (L ++ [m]) ∗ gsInvK γk (L ++ [m]) ∗ grantOutK γk rq τ0 γg L := by
  iintro #Hn #Hpr #Hτ HL Heo Hgs
  imod (eoInvK_snocK (GF := GF) γk L m h) $$ Heo with Heo
  imod (gsInvK_snoc (GF := GF) γk L m τ0) $$ [Hgs] with ⟨Hgs, Hnew⟩
  · iframe Hgs Hn
    iintro %hrv
    iapply Hτ
    ipureintro
    rw [← hm]; exact hrv.2
  cases hr : rqRevGrantId γk.lm rq with
  | none =>
    have e : grantOutK (GF := GF) γk rq τ0 γg L = iprop(True) := by unfold grantOutK; rw [hr]
    rw [e]
    imodintro
    iframe HL Heo Hgs
  | some id =>
    have hr' := hr
    unfold rqRevGrantId at hr'
    split at hr'
    · rename_i hrk
      obtain ⟨g, hg, hgid⟩ := Option.map_eq_some_iff.1 hr'
      have e : grantOutK (GF := GF) γk rq τ0 γg L = iprop(id ↪[γk.lt.gs]□ τ0 ∗ stampOkK γk (kvClaim γk L) τ0 ∗
          (⌜sint.Z g.ttl ≤ maxLeaseTTL⌝ → promiseWitK γk id (kvClaim γk L) ∗
            ttlK γk id (lease.grantTTL γk.lt.mt g.ttl)) ∗
          □ (∀ Pc : List EntryModel, monoListLbOwn γk.rlog Pc -∗
            ⌜Pc.length < 2 ^ 64 → lastIsClaim γk Pc (uint.nat (kvClaim γk L)) → id ∉ (kvLeases γk Pc).ids⌝) ∗
          kvRes γg (fun _ => iprop(∃ γt : GName, id ↪[γk.lt.go]□ γt ∗ token γt ∗ revokeTokK γk id))
            (kvModelSt γk L)) := by
        unfold grantOutK; rw [hr, hg]
      rw [e]
      have hm' : entryRevGrantId γk.lm m = some id := by rw [hm, hr]
      have hnd' := hnd
      rw [logRevGrantIds_snoc, hm'] at hnd'
      replace hnd' : (logRevGrantIds γk.lm L ++ [id]).Nodup := hnd'
      have hfresh : id ∉ logRevGrantIds γk.lm L := fun hin =>
        (List.pairwise_append.1 hnd').2.2 id hin id (List.mem_singleton_self id) rfl
      ihave ⟨#Hs, %γt, #Ho, Ht, Hrt⟩ := Hnew $$ %id %(And.intro hrk.1 (And.intro hm' hfresh))
      ihave #Hτ0 := Hτ $$ %(Option.some_ne_none id)
      imod (register_mint (GF := GF) γk γ E hE τ0) $$ Hpr Hτ0 with ⟨%i, %S, #Hi, #HS⟩
      have hlen : (L ++ [m]).length < 2 ^ 64 := by
        have := h.2; simp only [List.length_append, List.length_singleton]; omega
      iunfold srvRLog at HL
      ihave %hS := regs_le_claim (GF := GF) γk γ _ (L ++ [m]) hlen heqv hrl S $$ HL HS
      ihave #Hlb := monoListLbOwn_get (GF := GF) γ.raft.log _ (L ++ [m]) $$ HL
      imod kvRes_alloc (GF := GF) γg (fun _ => iprop(∃ γt : GName, id ↪[γk.lt.go]□ γt ∗ token γt ∗ revokeTokK γk id))
        (kvModelSt γk L) E $$ [Ht Hrt] with #Hres
      · iexists γt; iframe Ho Ht Hrt
      have hcl := kvClaim_snoc_grant γk L m id hm'
      imodintro
      iunfold srvRLog
      iframe HL Heo Hgs Hs Hres
      isplitl []
      · iunfold stampOkK
        iexists i, S
        iframe Hi
        ipureintro
        intro c hcS
        rw [← hcl]; exact hS c hcS
      isplitl []
      · iintro %httl
        have hin := hls id g hr hg httl
        isplitl []
        · iunfold promiseWitK
          iexists (L ++ [m])
          rw [hrl]
          iframe Hlb
          ipureintro
          exact ⟨hcl, List.mem_map.2 ⟨(id, g.ttl), hin, rfl⟩, hnd⟩
        · iunfold ttlK
          iexists (L ++ [m]), g.ttl
          rw [hrl]
          iframe Hlb
          ipureintro
          exact ⟨hin, rfl⟩
      · imodintro
        rw [hrl]
        iintro %Pc #HPc
        ihave %hc := mono_list_lb_valid γ.raft.log Pc (L ++ [m]) $$ HPc Hlb
        ipureintro
        intro hlen hl
        exact grant_lastIsClaim_fresh γk L m id Pc hrk.1 hfr hfresh hc hlen hl
    · cases hr'

/-! ### The promises' invariant (§1.3) -/

theorem pevOkK_promise (γk : KVNames) (id c : w64) (X : Rat) :
    pevOkK (GF := GF) γk id (false, c, X) = promiseOkK γk id c X := rfl

theorem pevOkK_close (γk : KVNames) (id c : w64) (τ : Rat) :
    pevOkK (GF := GF) γk id (true, c, τ) = iprop(realTimeLbK γk τ ∗ closeOkK γk id c τ) := rfl

/-- Two justified events are related (a promise is at most every close it is under). -/
theorem pev_pair (γk : KVNames) (id : w64) (p q : PEv) :
    ⊢ pevOkK (GF := GF) γk id p -∗ pevOkK γk id q -∗
      |={(⊤ : CoPset) \ ↑promiseN}=> ⌜pevRel p q ∧ pevRel q p⌝ := by
  obtain ⟨bp, cp, Xp⟩ := p
  obtain ⟨bq, cq, Xq⟩ := q
  cases bp <;> cases bq
  · iintro - -
    imodintro
    ipureintro
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · rw [pevOkK_promise, pevOkK_close]
    iintro #Hp ⟨-, #Hc⟩
    by_cases h : uint.Z cp ≤ uint.Z cq
    · iunfold closeOkK at Hc
      imod Hc $$ %cp %Xp %h Hp with %hle
      imodintro
      ipureintro
      exact ⟨fun h => (by cases h), fun _ _ _ => hle⟩
    · imodintro
      ipureintro
      exact ⟨fun h' => (by cases h'), fun _ _ hc => absurd hc h⟩
  · rw [pevOkK_promise, pevOkK_close]
    iintro ⟨-, #Hc⟩ #Hq
    by_cases h : uint.Z cq ≤ uint.Z cp
    · iunfold closeOkK at Hc
      imod Hc $$ %cq %Xq %h Hq with %hle
      imodintro
      ipureintro
      exact ⟨fun _ _ _ => hle, fun h => (by cases h)⟩
    · imodintro
      ipureintro
      exact ⟨fun _ _ hc => absurd hc h, fun h' => (by cases h')⟩
  · iintro - -
    imodintro
    ipureintro
    exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- A justified event against a list of them. -/
theorem pev_against (γk : KVNames) (id : w64) (p : PEv) (ps : List PEv) :
    ⊢ pevOkK (GF := GF) γk id p -∗ ([∗list] q ∈ ps, pevOkK γk id q) -∗
      |={(⊤ : CoPset) \ ↑promiseN}=> ⌜∀ q ∈ ps, pevRel p q ∧ pevRel q p⌝ := by
  induction ps with
  | nil =>
    iintro - -
    imodintro
    ipureintro
    intro q hq
    cases hq
  | cons q ps ih =>
    iintro #Hp Hl
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hl with ⟨#Hq, Hl⟩
    imod (pev_pair γk id p q) $$ Hp Hq with %h1
    imod ih $$ Hp Hl with %h2
    imodintro
    ipureintro
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h1
    · exact h2 r hr

/-- **An append to lease `id`'s promise list** (a promise or a close), justified: checked against every event
already there (a later credit strips the invariant's `▷` off their justifications). -/
theorem pev_append (γk : KVNames) (id : w64) (p : PEv) :
    ⊢ inv promiseN (promiseInvK (GF := GF) γk) -∗ £ 1 -∗ pevOkK γk id p -∗
      |={⊤}=> ∃ (γp : GName) (ps : List PEv), id ↪[γk.lp]□ γp ∗ monoListLbOwn γp ps ∗ ⌜p ∈ ps ∧ pevOk ps⌝ := by
  iintro #Hinv Hlc #Hp
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := (⊤ : CoPset) \ ↑promiseN) $$ Hlc Hi with Hi
  iunfold promiseInvK at Hi
  icases Hi with ⟨%Lm, HA, Hm⟩
  cases hl : Lm.lookup id with
  | none =>
    imod (mono_list_own_alloc (GF := GF) ([p] : List PEv)) with ⟨%γp, Ha, #Hlb⟩
    imod (ghost_map_insert_persist (GF := GF) (γ := γk.lp) id γp hl) $$ HA with ⟨HA, #He⟩
    imod Hclose $$ [HA Hm Ha] with -
    · inext
      iunfold promiseInvK
      iexists Lm.insert id γp
      iframe HA
      iapply (BigSepM.bigSepM_insert (Φ := fun i γ => iprop(i ↪[γk.lp]□ γ ∗ ∃ ps : List PEv,
        monoListAuthOwn (GF := GF) γ 1 ps ∗ ⌜pevOk ps⌝ ∗ [∗list] q ∈ ps, pevOkK γk i q)) hl).2
      iframe Hm He
      iexists [p]
      iframe Ha
      isplitr
      · ipureintro; exact pevOk_singleton p
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
        iexact Hp
    imodintro
    iexists γp, [p]
    iframe He Hlb
    ipureintro
    exact ⟨List.mem_singleton_self p, pevOk_singleton p⟩
  | some γp =>
    icases (BigSepM.bigSepM_lookup_acc (Φ := fun i γ => iprop(i ↪[γk.lp]□ γ ∗ ∃ ps : List PEv,
        monoListAuthOwn (GF := GF) γ 1 ps ∗ ⌜pevOk ps⌝ ∗ [∗list] q ∈ ps, pevOkK γk i q)) hl).1 $$ Hm with
      ⟨⟨#He, %ps, Ha, %hok, #Hl⟩, Hback⟩
    imod (pev_against γk id p ps) $$ Hp Hl with %hrel
    imod (monoListAuthOwn_update_app (GF := GF) (γ := γp) (l := ps) [p]) $$ Ha with ⟨Ha, #Hlb⟩
    have hok' : pevOk (ps ++ [p]) := pevOk_snoc hok hrel
    imod Hclose $$ [HA Hback Ha] with -
    · inext
      iunfold promiseInvK
      iexists Lm
      iframe HA
      iapply Hback
      iframe He
      iexists ps ++ [p]
      iframe Ha
      isplitr
      · ipureintro; exact hok'
      · iapply (BigSepL.bigSepL_snoc (PROP := IProp GF)).2
        iframe Hl Hp
    imodintro
    iexists γp, ps ++ [p]
    iframe He Hlb
    ipureintro
    exact ⟨List.mem_append_right _ (List.mem_singleton_self p), hok'⟩

/-- **A promise's mint** (§3): a justified promise becomes the client's `validUntilUnderK`. -/
theorem promiseK_mint (γk : KVNames) (id c : w64) (X : Rat) :
    ⊢ inv promiseN (promiseInvK (GF := GF) γk) -∗ £ 1 -∗ promiseOkK γk id c X -∗
      |={⊤}=> validUntilUnderK γk id c X := by
  iintro #Hinv Hlc #Hp
  ihave #Hw : promiseWitK (GF := GF) γk id c $$ [Hp]
  · iunfold promiseOkK at Hp
    icases Hp with ⟨#Hw, -⟩
    iexact Hw
  rw [← pevOkK_promise]
  imod (pev_append γk id (false, c, X)) $$ Hinv Hlc Hp with ⟨%γp, %ps, #He, #Hlb, %hps⟩
  imodintro
  iunfold validUntilUnderK
  iframe Hw
  iexists γp, ps
  iframe He Hlb
  ipureintro
  exact hps

/-- **A close's mint** (§4, `promisesPastUpTo`'s construction): a justified close becomes `closedK`. -/
theorem closedK_mint (γk : KVNames) (id c : w64) (τn : Rat) :
    ⊢ inv promiseN (promiseInvK (GF := GF) γk) -∗ £ 1 -∗ realTimeLbK γk τn -∗ closeOkK γk id c τn -∗
      |={⊤}=> closedK γk id c τn := by
  iintro #Hinv Hlc #Ht #Hc
  ihave #Hp : pevOkK (GF := GF) γk id (true, c, τn) $$ [Ht Hc]
  · rw [pevOkK_close]; iframe Ht Hc
  imod (pev_append γk id (true, c, τn)) $$ Hinv Hlc Hp with ⟨%γp, %ps, #He, #Hlb, %hps⟩
  imodintro
  iunfold closedK
  iframe Ht
  iexists γp, ps
  iframe He Hlb
  ipureintro
  exact hps

/-- **`promisesPastUpTo` from a justified close** (§4). -/
theorem promisesPastUpTo_mint (γk : KVNames) (id c : w64) (τn : Rat) :
    ⊢ inv promiseN (promiseInvK (GF := GF) γk) -∗ £ 1 -∗ realTimeLbK γk τn -∗ closeOkK γk id c τn -∗
      |={⊤}=> promisesPastUpTo γk id c := by
  iintro #Hinv Hlc #Ht #Hc
  imod (closedK_mint γk id c τn) $$ Hinv Hlc Ht Hc with #Hcl
  imodintro
  iapply (promisesPastUpTo_of_closed γk id c τn)
  iexact Hcl

/-! ### The server's saved predicates (§1.3) -/

/-- **The ids `ids` are live at the epoch `ε` of the lessor `γl`** (`W`, §1.3 [M2]): `ε`'s owner is `γl`, and at a
committed prefix whose latest claim is `ε` every id of `ids` is live. -/
def srvW (γk : KVNames) (γl : GName) (ids : List w64) (ε : Nat) : IProp GF :=
  iprop(ε ↪[γk.lt.eo]□ (some γl : Option GName) ∗ ∃ P : List EntryModel, monoListLbOwn γk.rlog P ∗
    ⌜uint.nat (kvClaim γk P) = ε ∧ ∀ id ∈ ids, id ∈ (kvLeases γk P).ids⌝)

instance srvW_persistent (γk : KVNames) (γl : GName) (ids : List w64) (ε : Nat) :
    Persistent (srvW (GF := GF) γk γl ids ε) := by
  unfold srvW; infer_instance

/-- `W` holds of fewer ids (the lessor's `wvLaw`, [L3]). -/
theorem srvW_mono (γk : KVNames) (γl : GName) {ids ids' : List w64} (ε : Nat) (h : ∀ x ∈ ids', x ∈ ids) :
    srvW (GF := GF) γk γl ids ε ⊢ srvW γk γl ids' ε := by
  iintro Hw
  iunfold srvW at Hw
  icases Hw with ⟨He, %P, HP, %hP⟩
  iunfold srvW
  iframe He
  iexists P
  iframe HP
  ipureintro
  exact ⟨hP.1, fun id hid => hP.2 id (h id hid)⟩

/-- **`id` was live when the epoch `ε` began** (`Wp`, §1.3); (#90 s23, `tmp/s23-plan.md` §4) with `ε`'s owner, so that
`Expired`'s payload names the sealed epoch's lessor (`closeOkK_of_seal`'s `eo`), and the prefix's grant ids distinct
(`hinc`, the grant-once argument). -/
def srvWp (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) : IProp GF :=
  iprop(ε ↪[γk.lt.eo]□ (some γl : Option GName) ∗ ∃ P : List EntryModel, monoListLbOwn γk.rlog P ∗
    ⌜lastIsClaim γk P ε ∧ id ∈ (kvLeases γk P).ids ∧ (logRevGrantIds γk.lm P).Nodup⌝)

instance srvWp_persistent (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) :
    Persistent (srvWp (GF := GF) γk γl id ε) := by
  unfold srvWp; infer_instance

/-- (S5c of the promise ghost, ledger 2026-12-10 pg19) **The server's evidence for the lease-primary claim `c` of
member `mid`, applied at the lessor's live set `T`** (`E.LPEv`, `srvLpFix`): in a revocable deployment, the cluster
grants leases (`lg`), the claim's spend (`claimSpend`), and a committed prefix `Pc` (a lower bound of the requested
log) that ends with the claim's entry, whose grant ids are distinct and at whose lease table every id of `T` is
live: what `srvWp` of each live id needs beside the `eo` record the spend makes. `True` otherwise. Persistent. -/
def srvLPEv (γk : KVNames) (lg : Bool) (mid c : w64) (T : List w64) : IProp GF :=
  if γk.lm = .revocable then
    iprop(⌜lg = true⌝ ∗ claimSpend γk mid (uint.nat c) ∗ ∃ Pc : List EntryModel, monoListLbOwn γk.rlog Pc ∗
      ⌜lastIsClaim γk Pc (uint.nat c) ∧ (logRevGrantIds γk.lm Pc).Nodup ∧ ∀ id ∈ T, id ∈ (kvLeases γk Pc).ids⌝)
  else iprop(True)

instance srvLPEv_persistent (γk : KVNames) (lg : Bool) (mid c : w64) (T : List w64) :
    Persistent (srvLPEv (GF := GF) γk lg mid c T) := by
  unfold srvLPEv; split <;> infer_instance

open Iris.ProofMode in
/-- The evidence moves to the lent share's list (`srv_lpOk`). -/
theorem srvLPEv_to (γk : KVNames) (lg : Bool) (mid c : w64) (T L : List w64) :
    srvLPEv (GF := GF) γk lg mid c T ∗ ⌜lg = true → L = T⌝ ⊢ srvLPEv γk lg mid c L := by
  unfold srvLPEv
  split
  · iintro ⟨⟨%Hlg, #Hsp, %Pc, #HPc, %HP⟩, %HLT⟩
    have hL : L = T := HLT Hlg
    subst hL
    iframe Hsp
    isplitr
    · ipureintro; exact Hlg
    iexists Pc
    iframe HPc
    ipureintro; exact HP
  · iintro -; itrivial

/-- **`id` was granted after the epoch `ε` began** (`Wg`, §1.3): not live at the prefix ending with `ε`'s claim,
live at a later prefix of the same claim, with its grant stamp; (#90 s23) with `ε`'s owner and the prefix's grant ids
distinct, as `srvWp`. (#90 pg89, ledger pg88 T3 / pg85 G1) The stamp is the lessor's named bound `τ0`. -/
def srvWg (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) (τ0 : Rat) : IProp GF :=
  iprop(ε ↪[γk.lt.eo]□ (some γl : Option GName) ∗ (∃ (P Pc : List EntryModel), monoListLbOwn γk.rlog P ∗
      ⌜uint.nat (kvClaim γk P) = ε ∧ Pc <+: P ∧ lastIsClaim γk Pc ε ∧ id ∉ (kvLeases γk Pc).ids ∧
        id ∈ (kvLeases γk P).ids ∧ (logRevGrantIds γk.lm P).Nodup⌝) ∗
    id ↪[γk.lt.gs]□ τ0)

instance srvWg_persistent (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) (τ0 : Rat) :
    Persistent (srvWg (GF := GF) γk γl id ε τ0) := by
  unfold srvWg; infer_instance

/-- (#90 pg96, S9's close) **Comparable prefixes ending with one claim's entry are equal**: the claim only grows along
a prefix (`kvClaim_mono_prefix`, the longer one shorter than `2^64`), and the shorter one, if strictly shorter, is a
prefix of the longer one's prefix before the claim's entry, whose claim is `ε - 1`. -/
theorem lastIsClaim_prefix_eq (γk : KVNames) (ε : Nat) {P Q : List EntryModel} (hpq : P <+: Q)
    (hQ : Q.length < 2 ^ 64) (hP : lastIsClaim γk P ε) (hQc : lastIsClaim γk Q ε) : P = Q := by
  obtain ⟨Q', e, hQe, hq'⟩ := hQc.2
  rcases Nat.lt_or_ge P.length Q.length with hl | hl
  · exfalso
    have hQ'Q : Q' <+: Q := by rw [hQe]; exact List.prefix_append _ _
    have hlen : Q.length = Q'.length + 1 := by rw [hQe]; simp
    have hpQ' : P <+: Q' := List.prefix_of_prefix_length_le hpq hQ'Q (by omega)
    have hm := kvClaim_mono_prefix γk P Q' hpQ' (by omega)
    have h1 := hP.1
    simp only [uint.Z, uint.nat] at hm h1 hq'
    omega
  · exact hpq.eq_of_length (Nat.le_antisymm hpq.length_le hl)

/-- (#90 pg96, S9's close; `closeOkK_of_seal`'s `hinc`) **`Wp` and `Wg` of one lease at one epoch contradict**: the
lease live at the prefix ending with the epoch's claim (`Wp`) and not live at one (`Wg`), the two prefixes comparable
(lower bounds of one log), so equal (`lastIsClaim_prefix_eq`), given the log's lengths below `2^64` (#90 pg97: under an
update at a mask `E`, as the KV invariant gives it, `kvInv_rlogLb_len`). -/
theorem srvWp_srvWg_false (γk : KVNames) (γl γl' : GName) (id : w64) (ε : Nat) (τ0 : Rat) (E : CoPset) :
    srvWp (GF := GF) γk γl id ε ∗ srvWg γk γl' id ε τ0 ∗
      □ (∀ P : List EntryModel, monoListLbOwn γk.rlog P -∗ |={E}=> ⌜P.length < 2 ^ 64⌝) ⊢ |={E}=> False := by
  unfold srvWp srvWg
  iintro ⟨⟨-, %P, #HP, %hP⟩, ⟨-, ⟨%Q, %Pc, #HQ, %hQ⟩, -⟩, #Hlen⟩
  ihave %Hc := mono_list_lb_valid γk.rlog P Q $$ HP HQ
  imod Hlen $$ %P HP with %HlP
  imod Hlen $$ %Q HQ with %HlQ
  imodintro
  ipureintro
  obtain ⟨-, hpcQ, hpc, hnin, -, -⟩ := hQ
  have hcmp : P <+: Pc ∨ Pc <+: P := by
    rcases Hc with h | h
    · rcases Nat.le_total P.length Pc.length with hl | hl
      · exact Or.inl (List.prefix_of_prefix_length_le h hpcQ hl)
      · exact Or.inr (List.prefix_of_prefix_length_le hpcQ h hl)
    · exact Or.inr (hpcQ.trans h)
  have heq : P = Pc := by
    rcases hcmp with h | h
    · exact lastIsClaim_prefix_eq γk ε h (by have := hpcQ.length_le; omega) hP.1 hpc
    · exact (lastIsClaim_prefix_eq γk ε h HlP hpc hP.1).symm
  subst heq
  exact hnin hP.2.1

/-- (#90 pg100, `closeOkK_of_seal`'s `hgr`, the promote arm) **`Wp` at `ε` contradicts a grant promise of `ε`**: the lease
live at the prefix ending with `ε`'s claim entry (`srvWp`), and not live at any such prefix (the grant disjunct's
conjunct, T-pg97a/T-pg99a), given the prefix's length below `2^64` (under an update at `E`, `kvInv_rlogLb_len`). -/
theorem srvWp_grantNl_false (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) (E : CoPset) :
    srvWp (GF := GF) γk γl id ε ∗
      □ (∀ Pc : List EntryModel, monoListLbOwn γk.rlog Pc -∗
        ⌜Pc.length < 2 ^ 64 → lastIsClaim γk Pc ε → id ∉ (kvLeases γk Pc).ids⌝) ∗
      □ (∀ P : List EntryModel, monoListLbOwn γk.rlog P -∗ |={E}=> ⌜P.length < 2 ^ 64⌝) ⊢ |={E}=> False := by
  unfold srvWp
  iintro ⟨⟨-, %P, #HP, %hP⟩, #Hnl, #Hlen⟩
  imod Hlen $$ %P HP with %hl
  ihave %hn := Hnl $$ %P HP
  imodintro
  ipureintro
  exact hn hl hP.1 hP.2.1

/-- The server's three predicates satisfy the lessor's law (`NewLessor`'s pin, `lessorTimePins`). -/
theorem srv_wvLaw (γk : KVNames) :
    lease.wvLaw (GF := GF) (lease.wvPred (srvW γk) (srvWp γk) (srvWg γk)) := by
  intro γ ids ids' ε h
  exact srvW_mono γk γ ε h

/-- (S5 step 5d of the promise ghost, ruling (a), ledger 2026-12-10 pg23) **The server's `W` pin**: `srvW` in a
revocable deployment, `True` otherwise (§0: a non-revocable deployment never promotes against a real ghost). -/
def srvWl (γk : KVNames) (γl : GName) (ids : List w64) (ε : Nat) : IProp GF :=
  if γk.lm = .revocable then srvW γk γl ids ε else iprop(True)

instance srvWl_persistent (γk : KVNames) (γl : GName) (ids : List w64) (ε : Nat) :
    Persistent (srvWl (GF := GF) γk γl ids ε) := by
  unfold srvWl; split <;> infer_instance

/-- (S5 step 5d, ledger 2026-12-10 pg23) **The server's `Wp` pin**: `srvWp` in a revocable deployment, `True`
otherwise. -/
def srvWlp (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) : IProp GF :=
  if γk.lm = .revocable then srvWp γk γl id ε else iprop(True)

instance srvWlp_persistent (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) :
    Persistent (srvWlp (GF := GF) γk γl id ε) := by
  unfold srvWlp; split <;> infer_instance

/-- (#90 S8c, 5e text 4, pg70's step 3) **The server's `Wg` pin**: `srvWg` in a revocable deployment, `True`
otherwise. -/
def srvWlg (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) (τ0 : Rat) : IProp GF :=
  if γk.lm = .revocable then srvWg γk γl id ε τ0 else iprop(True)

instance srvWlg_persistent (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) (τ0 : Rat) :
    Persistent (srvWlg (GF := GF) γk γl id ε τ0) := by
  unfold srvWlg; split <;> infer_instance

/-- Outside a revocable deployment the server's `Wg` pin is trivial. -/
theorem srvWlg_nonRev (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) (τ0 : Rat) (h : ¬ γk.lm = .revocable)
    (P : IProp GF) :
    P ⊢ srvWlg (GF := GF) γk γl id ε τ0 := by
  unfold srvWlg; rw [if_neg h]
  iintro -; itrivial

/-- (#90 pg53, S8c) **The server's TTL pin**: in a revocable deployment `t` is the lessors' TTL of `id`'s committed
request (`ttlK`'s content). (#90 lease-timing, the TTL tie, ledger Session 62) In every mode, `t` is `MaxLeaseTTL` in a
deployment that grants only it (`γk.lt.cap`: the pin's law `srvWlt_nx`, what `xhistOk_ttl_nx` takes). -/
def srvWlt (γk : KVNames) (γl : GName) (id : w64) (t : Int) : IProp GF :=
  if γk.lm = .revocable then
    iprop(∃ (P : List EntryModel) (tr : w64), monoListLbOwn γk.rlog P ∗
      ⌜(id, tr) ∈ kvLeases γk P ∧ t = sint.Z (lease.grantTTL γk.lt.mt tr) ∧
        (γk.lt.cap = true → t = 946080000)⌝)
  else iprop(⌜γk.lt.cap = true → t = 946080000⌝)

instance srvWlt_persistent (γk : KVNames) (γl : GName) (id : w64) (t : Int) :
    Persistent (srvWlt (GF := GF) γk γl id t) := by
  unfold srvWlt; split <;> infer_instance

/-- `srvWlt`'s revocable arm. -/
theorem srvWlt_elim (γk : KVNames) (γl : GName) (id : w64) (t : Int) :
    srvWlt (GF := GF) γk γl id t ⊢ ⌜γk.lm = .revocable⌝ -∗ ∃ (P : List EntryModel) (tr : w64),
      monoListLbOwn γk.rlog P ∗ ⌜(id, tr) ∈ kvLeases γk P ∧ t = sint.Z (lease.grantTTL γk.lt.mt tr)⌝ := by
  unfold srvWlt
  split
  · iintro H %_
    icases H with ⟨%P, %tr, #HP, %h⟩
    iexists P, tr
    iframe HP
    ipureintro; exact ⟨h.1, h.2.1⟩
  · rename_i h
    iintro - %h'
    iexfalso; ipureintro; exact h h'

/-- (#90 lease-timing, the TTL tie, ledger Session 62) **The server's TTL pin's law**: what the pin holds of a TTL is
`MaxLeaseTTL` in a deployment that grants only it (`γk.lt.cap`). -/
theorem srvWlt_nx (γk : KVNames) (γl : GName) (id : w64) (t : Int) :
    srvWlt (GF := GF) γk γl id t ⊢ ⌜γk.lt.cap = true → t = 946080000⌝ := by
  unfold srvWlt
  split
  · iintro H
    icases H with ⟨%P, %tr, -, %h⟩
    ipureintro; exact h.2.2
  · iintro %h
    ipureintro; exact h

/-- (#90 lease-timing, the TTL tie) **The pin's law as `lease.xhistOk_ttl_nx`/`lease.ttlRec_nx` take it**, at
`nx = γk.lt.cap`. -/
theorem srvWlt_law (γk : KVNames) (γl : GName) :
    ⊢ □ (∀ (id' : w64) (t' : Int), srvWlt (GF := GF) γk γl id' t' -∗
      ⌜γk.lt.cap = true → t' = 946080000⌝) := by
  imodintro
  iintro %id' %t' H
  iapply srvWlt_nx γk γl id' t'
  iexact H

/-- (#90 lease-timing, the TTL tie, ledger Session 62) **Every entry of a lease's expiry history of the server's lessor
has the cap as its TTL in a deployment that grants only it** (`lease.xhistOk_ttl_nx` at the server's pin `srvWlt γk`, with its
law `srvWlt_law`): what `Lease.Remaining`'s caller, holding the lessor's TTL pin (`srvLessorEpoch_ttlNx`,
`srvLpFix.ttlNx`) and an entry of the history the time invariant keeps, reads for `Remaining_pos`'s
`⌜t = 946080000⌝` when `γk.lt.cap`. The pin: `srvLessorEpoch_ttlPin`/`srvLpFix.ttlPin` (InvApplier). -/
theorem srv_xhist_ttl_nx (γk : KVNames) (γl : GName) (id : w64) (h : List lease.XEntry)
    (Es : GMap Nat (Rat × Int × Int)) (i : Nat) (x : lease.XEntry) (hx : h[i]? = some x) :
    lease.lessorTtlPin (GF := GF) γl (srvWlt γk) ∗ lease.xhistOk γl id h Es ⊢
      ▷ ⌜γk.lt.cap = true → x.t = 946080000⌝ := by
  iintro ⟨#Hp, Hh⟩
  iapply (lease.xhistOk_ttl_nx (GF := GF) γl (srvWlt γk) γk.lt.cap id h Es i x hx)
  isplitr
  · iexact Hp
  isplitr [Hh]
  · iapply (srvWlt_law (GF := GF) γk γl)
  · iexact Hh

/-- (#90 lease-timing, the TTL tie) **A grant's lessor TTL at `MaxLeaseTTL`**: `grantTTL mt ttl` is the request's
`ttl` when the minimum `mt` is at most it. -/
theorem grantTTL_cap (mt ttl : w64) (hmt : sint.Z mt ≤ 946080000) (ht : sint.Z ttl = 946080000) :
    sint.Z (lease.grantTTL mt ttl) = 946080000 := by
  unfold lease.grantTTL
  rw [if_neg (by omega)]
  exact ht

/-- (#90 S8c, 5e text 4′, ledger pg70, coordinator-E #84 7610566420) **The server's evidence of a grant of `id` at the
claim `ε`** (`E.GrantEv`, `srvLpFix`): in a revocable deployment at a claim past `0`, a committed prefix `P` at the
claim, live `id`, with distinct grant ids, above a prefix `Pc` ending with the claim's entry at which `id` is not live,
and `id`'s grant stamp: `srvWg`'s body without its `eo` record. `True` otherwise. Persistent. (#90 pg89, ledger pg88
T2) The stamp with real time past it (`realTimeLbK`, `gsInvK`'s). -/
def srvGrantEv (γk : KVNames) (id : w64) (ε : Nat) : IProp GF :=
  if γk.lm = .revocable ∧ ε ≠ 0 then
    iprop((∃ (P Pc : List EntryModel), monoListLbOwn γk.rlog P ∗
        ⌜uint.nat (kvClaim γk P) = ε ∧ Pc <+: P ∧ lastIsClaim γk Pc ε ∧ id ∉ (kvLeases γk Pc).ids ∧
          id ∈ (kvLeases γk P).ids ∧ (logRevGrantIds γk.lm P).Nodup⌝) ∗
      ∃ τ0 : Rat, id ↪[γk.lt.gs]□ τ0 ∗ realTimeLbK γk τ0)
  else iprop(True)

instance srvGrantEv_persistent (γk : KVNames) (id : w64) (ε : Nat) :
    Persistent (srvGrantEv (GF := GF) γk id ε) := by
  unfold srvGrantEv; split <;> infer_instance

/-- (#90 S8c, pg70's step 3) **A grant's evidence at a claim past `0`, with the epoch's `eo` record, is the server's
`Wg` pin** (`srvLeLend`'s primary arm), (#90 pg89) at the evidence's stamp `τ0`, with real time past it. -/
theorem srvWlg_of_grantEv (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) (hrv : γk.lm = .revocable)
    (hne : ε ≠ 0) :
    ε ↪[γk.lt.eo]□ (some γl : Option GName) ∗ srvGrantEv (GF := GF) γk id ε ⊢
      ∃ τ0 : Rat, realTimeLbK γk τ0 ∗ srvWlg γk γl id ε τ0 := by
  unfold srvGrantEv
  rw [if_pos (show γk.lm = .revocable ∧ ε ≠ 0 from ⟨hrv, hne⟩)]
  iintro ⟨#He, #HP, %τ0, #Hs, #Hlb⟩
  iexists τ0
  unfold srvWlg srvWg
  rw [if_pos hrv]
  iframe Hlb He HP Hs

/-- (#90 S8c, ledger pg53 (B)) **The server's evidence of a grant of `id` at the request TTL `ttl`**
(`E.GrantTtlEv`, `srvLpFix`): in a revocable deployment, a committed prefix whose lease table holds `(id, ttl)`;
`True` otherwise. Persistent. (#90 lease-timing, the TTL tie, ledger Session 62) In every mode, the lessor's TTL
`grantTTL mt ttl` is `MaxLeaseTTL` in a deployment that grants only it (`γk.lt.cap`), for `srvWlt`'s. -/
def srvGrantTtlEv (γk : KVNames) (id ttl : w64) (_T : List w64) (_i : Nat) : IProp GF :=
  if γk.lm = .revocable then
    iprop(∃ P : List EntryModel, monoListLbOwn γk.rlog P ∗ ⌜(id, ttl) ∈ kvLeases γk P ∧
      (γk.lt.cap = true → sint.Z (lease.grantTTL γk.lt.mt ttl) = 946080000)⌝)
  else iprop(⌜γk.lt.cap = true → sint.Z (lease.grantTTL γk.lt.mt ttl) = 946080000⌝)

instance srvGrantTtlEv_persistent (γk : KVNames) (id ttl : w64) (T : List w64) (i : Nat) :
    Persistent (srvGrantTtlEv (GF := GF) γk id ttl T i) := by
  unfold srvGrantTtlEv; split <;> infer_instance

/-- (#90 keepAliveOnce LT, ledger Sessions 18-21) **An entry's lease-map evidence** (persistent): a committed prefix
after the start through the raft index `i` whose lease domain is `D` (membership). Held in every lease mode (Session
21, 4). The LT part of the server's `GrantTtlEv`/`RevokeEv` instances. -/
def srvLtEv (γr : ReadNames) (i : Nat) (D : List w64) : IProp GF :=
  iprop(∃ P : List EntryModel, srvRLogLb γr.raft P ∗
    ⌜uint.nat γr.raft.ai0 + P.length = i ∧ ∀ id, id ∈ (kvLeases γr.kv P).ids ↔ id ∈ D⌝)

instance srvLtEv_persistent (γr : ReadNames) (i : Nat) (D : List w64) : Persistent (srvLtEv (GF := GF) γr i D) := by
  unfold srvLtEv; infer_instance

/-- (LT, ledger Sessions 18-21) **The server's grant TTL evidence with its lease-map part** (`E.GrantTtlEv`): the TTL
evidence (`srvGrantTtlEv`, revocable only) and, in every mode, the entry's evidence at the live set `T` with the grant's
id added. -/
def srvGrantTtlEvL (γr : ReadNames) (id ttl : w64) (T : List w64) (i : Nat) : IProp GF :=
  iprop(srvGrantTtlEv γr.kv id ttl T i ∗ srvLtEv γr i (id :: T))

instance srvGrantTtlEvL_persistent (γr : ReadNames) (id ttl : w64) (T : List w64) (i : Nat) :
    Persistent (srvGrantTtlEvL (GF := GF) γr id ttl T i) := by
  unfold srvGrantTtlEvL; infer_instance

/-- (LT, ledger Sessions 18-21) **The server's revoke evidence** (`E.RevokeEv`): the entry's evidence at the live set
`T` without `id`. -/
def srvRevokeEv (γr : ReadNames) (id : w64) (T : List w64) (i : Nat) : IProp GF :=
  srvLtEv γr i (T.filter (· != id))

instance srvRevokeEv_persistent (γr : ReadNames) (id : w64) (T : List w64) (i : Nat) :
    Persistent (srvRevokeEv (GF := GF) γr id T i) := by
  unfold srvRevokeEv; infer_instance

/-- (LT) **The TTL part of `srvGrantTtlEvL`** (what `srvLpFix`'s TTL law reads). -/
theorem srvGrantTtlEvL_ttl (γr : ReadNames) (id ttl : w64) (T : List w64) (i : Nat) :
    srvGrantTtlEvL (GF := GF) γr id ttl T i ⊢ srvGrantTtlEv γr.kv id ttl T i := by
  unfold srvGrantTtlEvL
  iintro ⟨#H, -⟩
  iexact H

/-- (#90 S8c, (B′)) **A grant's TTL evidence is a TTL record** of the server's lessor (through its pin `srvWlt`), at the
cluster's minimum TTL. -/
theorem ttlRec_of_grantTtlEv (γk : KVNames) (γl : GName) (id ttl : w64) (T : List w64) (i : Nat) :
    lease.lessorTtlPin (GF := GF) γl (srvWlt γk) ∗ srvGrantTtlEv γk id ttl T i ⊢
      lease.ttlRec γl id (sint.Z (lease.grantTTL γk.lt.mt ttl)) := by
  by_cases hrv : γk.lm = .revocable
  · have e1 : srvGrantTtlEv (GF := GF) γk id ttl T i =
        iprop(∃ P : List EntryModel, monoListLbOwn γk.rlog P ∗ ⌜(id, ttl) ∈ kvLeases γk P ∧
          (γk.lt.cap = true → sint.Z (lease.grantTTL γk.lt.mt ttl) = 946080000)⌝) := by
      unfold srvGrantTtlEv; rw [if_pos hrv]
    have e2 : srvWlt (GF := GF) γk γl id (sint.Z (lease.grantTTL γk.lt.mt ttl)) =
        iprop(∃ (P : List EntryModel) (tr : w64), monoListLbOwn γk.rlog P ∗
          ⌜(id, tr) ∈ kvLeases γk P ∧ sint.Z (lease.grantTTL γk.lt.mt ttl) = sint.Z (lease.grantTTL γk.lt.mt tr) ∧
            (γk.lt.cap = true → sint.Z (lease.grantTTL γk.lt.mt ttl) = 946080000)⌝) := by
      unfold srvWlt; rw [if_pos hrv]
    rw [e1]
    iintro ⟨#Hp, %P, #HP, %hP⟩
    iapply lease.ttlRec_of_pin γl (srvWlt γk) id _
    iframe Hp
    rw [e2]
    imodintro
    iexists P, ttl
    iframe HP
    ipureintro; exact ⟨hP.1, rfl, hP.2⟩
  · have e1 : srvGrantTtlEv (GF := GF) γk id ttl T i =
        iprop(⌜γk.lt.cap = true → sint.Z (lease.grantTTL γk.lt.mt ttl) = 946080000⌝) := by
      unfold srvGrantTtlEv; rw [if_neg hrv]
    have e2 : srvWlt (GF := GF) γk γl id (sint.Z (lease.grantTTL γk.lt.mt ttl)) =
        iprop(⌜γk.lt.cap = true → sint.Z (lease.grantTTL γk.lt.mt ttl) = 946080000⌝) := by
      unfold srvWlt; rw [if_neg hrv]
    rw [e1]
    iintro ⟨#Hp, %hnx⟩
    iapply lease.ttlRec_of_pin γl (srvWlt γk) id _
    iframe Hp
    rw [e2]
    imodintro; ipureintro; exact hnx

/-- (#90 pg53, S8c) **A TTL record of the server's lessor is `ttlK`'s** (in a revocable deployment), after a step. -/
theorem ttlK_of_ttlRec (γk : KVNames) (γl : GName) (id ttl : w64) :
    lease.lessorTtlPin (GF := GF) γl (srvWlt γk) ∗ lease.ttlRec γl id (sint.Z ttl) ⊢
      ▷ (⌜γk.lm = .revocable⌝ -∗ ttlK γk id ttl) := by
  iintro ⟨#Hp, #Hr⟩
  ihave #HW := lease.ttlRec_pin γl (srvWlt γk) id (sint.Z ttl) $$ [$Hp $Hr]
  inext
  iintro %hrv
  ihave HW' := srvWlt_elim γk γl id (sint.Z ttl) $$ HW
  ihave HW'' := HW' $$ %hrv
  icases HW'' with ⟨%P, %tr, #HP, %hP⟩
  iunfold ttlK
  iexists P, tr
  iframe HP
  ipureintro
  exact ⟨hP.1, BitVec.eq_of_toInt_eq hP.2⟩

/-- (#90 pg86, W4; pg82's T2 text, ruling (2) of #84 7614652907, coordinator-E #84 7616100597) **The epoch `ε` of the
lessor `γl` started from a promotion record** (persistent): a claim `k` (`ε` itself) with its promotion record at the
reached time `τp` and lessor `γl`, and, in the class the lessor's floor facts are proved in (`xS3` and the lessor's
no-expiry bit `false`, `lessorNx γl false`; nx, D1, until 2026-12-11 `xS3 ∧ ¬ leasesNoExpiry`), the epoch's start recorded
at or after `τp`. What the revoke path reads off `Expired`'s `epochStart` through the start pin (`srvWls`). -/
def promoStartK (γk : KVNames) (γl : GName) (ε : Nat) : IProp GF :=
  iprop(∃ (k : w64) (τp : Rat), ⌜uint.nat k = ε⌝ ∗ promoRecK γk k τp γl ∗
    □ (⌜lease.xS3⌝ -∗ lease.lessorNx γl false -∗ ∃ (τs : Rat) (ms : Int), lease.epochRec γl ε τs ms γk.lt.D ∗ ⌜τp ≤ τs⌝))

instance promoStartK_persistent (γk : KVNames) (γl : GName) (ε : Nat) :
    Persistent (promoStartK (GF := GF) γk γl ε) := by
  unfold promoStartK; infer_instance

/-- (#90 pg86, W4) **The server's start pin** (`Ws`): `promoStartK` in a revocable deployment, `True` otherwise (no
promotion record outside one, as `srvWl`, `srvWlp`, `srvWlg`, `srvWlt`). -/
def srvWls (γk : KVNames) (γl : GName) (ε : Nat) : IProp GF :=
  if γk.lm = .revocable then promoStartK γk γl ε else iprop(True)

instance srvWls_persistent (γk : KVNames) (γl : GName) (ε : Nat) :
    Persistent (srvWls (GF := GF) γk γl ε) := by
  unfold srvWls; split <;> infer_instance

/-- The server's pins as `NewServer` passes them (`srvWl`, `srvWlp`, `srvWlg`) satisfy the lessor's law. -/
theorem srv_wvLawT (γk : KVNames) :
    lease.wvLaw (GF := GF) (lease.wvPred (srvWl γk) (srvWlp γk) (srvWlg γk)) := by
  intro γ ids ids' ε h
  show srvWl γk γ ids ε ⊢ srvWl γk γ ids' ε
  unfold srvWl
  split
  · exact srvW_mono γk γ ε h
  · exact .rfl

/-- (Lease stage B, #90 ruling 1 (b), ledger 2026-12-08) **The server's lessor's saved predicates** (persistent; #90 pg80, ledger pg78 (A): moved down from `InvApplier.lean`, for `claimMineTie`), as
`NewServer`/`NewServerR` pass them to `NewLessor`. (S5 step 5d of the promise ghost, ruling (a), coordinator-E #84
7595910631, ledger 2026-12-10 pg23) `W` and `Wp` the server's (`srvWl`, `srvWlp`): in a revocable deployment
`lessorTimePins γl (srvW γk) (srvWp γk) (srvWg γk)` (`srvWPins_revocable`), trivial otherwise. (#90 S8c, 5e text 4,
pg70's step 3) The grant slot `Wg` the server's (`srvWlg`; until then `True`). (#90 pg66, S8c's (B), ledger pg65 (R1)) And the lessor's
TTL pin at the server's (`srvWlt`, `NewLessor`'s), from which `applySnapshot` gives `Recover` its records' TTL records.
(#90 pg86, W4, coordinator-E #84 7616100597, ledger pg86) And the lessor's start pin at the server's (`srvWls`: the
epoch's `promoStartK`), which every started epoch carries (`lease.epochRec_ws`). -/
abbrev srvWPins (γk : KVNames) (γl : GName) : IProp GF :=
  iprop(lease.lessorTimePins γl (srvWl γk) (srvWlp γk) (srvWlg γk) ∗ lease.lessorTtlPin γl (srvWlt γk) ∗
    lease.lessorStartPin γl (srvWls γk))

/-- In a revocable deployment the server's pins are `srvW`, `srvWp` and `srvWg`. -/
theorem srvWPins_revocable (γk : KVNames) (γl : GName) (h : γk.lm = .revocable) :
    srvWPins (GF := GF) γk γl = iprop(lease.lessorTimePins γl (srvW γk) (srvWp γk) (srvWg γk) ∗
      lease.lessorTtlPin γl (srvWlt γk) ∗ lease.lessorStartPin γl (srvWls γk)) := by
  have h1 : srvWl (GF := GF) γk = srvW γk := by
    funext a b c; simp only [srvWl, if_pos h]
  have h2 : srvWlp (GF := GF) γk = srvWp γk := by
    funext a b c; simp only [srvWlp, if_pos h]
  have h3 : srvWlg (GF := GF) γk = srvWg γk := by
    funext a b c d; simp only [srvWlg, if_pos h]
  unfold srvWPins; rw [h1, h2, h3]

/-- (#90 pg80) **What each of the server's three predicates says of `[id]` at `ε`**: `ε`'s owner, and a committed
prefix whose latest claim is `ε` with `id` live. -/
theorem srvWv_claimPrefix (γk : KVNames) (γl : GName) (id : w64) (k ε : Nat) (τ : Rat) :
    lease.wvPred (GF := GF) (srvW γk) (srvWp γk) (srvWg γk) (k, γl, [id], ε, τ) ⊢
      ε ↪[γk.lt.eo]□ (some γl : Option GName) ∗ ∃ P : List EntryModel, monoListLbOwn γk.rlog P ∗
        ⌜uint.nat (kvClaim γk P) = ε ∧ id ∈ (kvLeases γk P).ids⌝ := by
  rcases k with _ | _ | k
  · show srvW γk γl [id] ε ⊢ _
    unfold srvW
    iintro ⟨#He, %P, #HP, %hP⟩
    iframe He
    iexists P
    iframe HP
    ipureintro
    exact ⟨hP.1, hP.2 id (List.mem_singleton_self id)⟩
  · show srvWp γk γl id ε ⊢ _
    unfold srvWp
    iintro ⟨#He, %P, #HP, %hP⟩
    iframe He
    iexists P
    iframe HP
    ipureintro
    exact ⟨hP.1.1, hP.2.1⟩
  · show srvWg γk γl id ε τ ⊢ _
    unfold srvWg
    iintro ⟨#He, ⟨%P, %Pc, #HP, %hP⟩, -⟩
    iframe He
    iexists P
    iframe HP
    ipureintro
    exact ⟨hP.1, hP.2.2.2.2.1⟩

/-- (#90 pg80, ledger pg78 (A)) **`Renew`'s witness through the server's pins** (in a revocable deployment), after a
step: the lessor's `lessorWv γl k [id] ε` and TTL record at the server's pins give `ε` as a claim `e`, its owner
record, a committed prefix at `e` with `id` live, and `ttlK` (what `promiseOkK_renew` takes, but the prefix's
`Nodup`, which the minter takes from the KV invariant). -/
theorem renewWit_of_pins (γk : KVNames) (γl : GName) (id ttl : w64) (k ε : Nat) (hrv : γk.lm = .revocable) :
    ⊢ srvWPins (GF := GF) γk γl -∗ lease.lessorWv γl k [id] ε -∗ lease.ttlRec γl id (sint.Z ttl) -∗
      ▷ ∃ (e : w64) (P : List EntryModel), ⌜uint.nat e = ε⌝ ∗ uint.nat e ↪[γk.lt.eo]□ (some γl : Option GName) ∗
        monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = e ∧ id ∈ (kvLeases γk P).ids⌝ ∗ ttlK γk id ttl := by
  rw [srvWPins_revocable γk γl hrv]
  iintro ⟨#Hp, #Htp, -⟩ #Hwv #Hrec
  ihave ⟨%τ, #HW⟩ := lease.lessorWv_pin γl (srvW γk) (srvWp γk) (srvWg γk) k [id] ε $$ [$Hp $Hwv]
  ihave #HT := ttlK_of_ttlRec γk γl id ttl $$ [$Htp $Hrec]
  inext
  ihave #Ht := HT $$ %hrv
  ihave ⟨#He, %P, #HP, %hP⟩ := srvWv_claimPrefix γk γl id k ε τ $$ HW
  iexists (kvClaim γk P), P
  rw [hP.1]
  isplitr
  · ipureintro; rfl
  iframe He HP Ht
  ipureintro
  exact ⟨rfl, hP.2⟩

/-! ### The server's mints (§3) -/

/-- **`renewMint`, the server's side** (§3): `Renew`'s refresh token of the epoch `ε` (owned by `γl`, `eo`), at least
the acknowledged promise, and the acknowledgement's registration validated for a claim `≤ ε` with the send time
within `D/(1+ρ)` of it: the promise is justified. -/
theorem promiseOkK_renew (γk : KVNames) (γl : GName) (id ε claim : w64) (n : Nat) (x : lease.XEntry) (τ0 τc : Rat)
    (t : w64)
    (hcl : uint.Z claim ≤ uint.Z ε) (hx : promiseUntilK τ0 t ≤ x.E)
    (hack : τ0 ≤ τc + (γk.lt.D : Rat) / (1 + Clock.rho)) :
    ⊢ promiseWitK γk id ε -∗ uint.nat ε ↪[γk.lt.eo]□ (some γl : Option GName) -∗
      lease.renewTok (GF := GF) γl id (uint.nat ε) n x -∗
      stampOkK γk claim τc -∗ ttlK γk id t -∗ promiseOkK γk id ε (promiseUntilK τ0 t) := by
  iintro #Hw #He #Htok #Hs #Ht
  iunfold promiseOkK
  iframe Hw
  isplitl
  · iexists τc, t
    ihave #Hs' := stampOkK_mono γk τc hcl $$ Hs
    iframe Hs' Ht
    ipureintro
    unfold promiseUntilK
    have hD : ((γk.lt.D + sint.Z t * 1000000000 : Int) : Rat) =
        (γk.lt.D : Rat) + ((sint.Z t * 1000000000 : Int) : Rat) := by push_cast; rfl
    rw [hD]
    unfold Clock.rho at hack ⊢
    grind
  · ileft
    iexists γl, n, x
    iframe He Htok
    ipureintro
    exact hx

/-- **`grantMint`, the server's side** (§3): a grant committed at the claim `c`, its stamp `τ0` registered and
validated for `c` (`stampOkK`, made at the commit): the grant promise is justified (its (F) at `τ := τ0` with `D ≥ 0`,
its (S) the stamp arm). -/
theorem promiseOkK_grant (γk : KVNames) (id c : w64) (τ0 : Rat) (t : w64) (hD : 0 ≤ γk.lt.D) :
    ⊢ promiseWitK γk id c -∗ id ↪[γk.lt.gs]□ τ0 -∗ stampOkK (GF := GF) γk c τ0 -∗ ttlK γk id t -∗
      □ (∀ Pc : List EntryModel, monoListLbOwn γk.rlog Pc -∗
        ⌜Pc.length < 2 ^ 64 → lastIsClaim γk Pc (uint.nat c) → id ∉ (kvLeases γk Pc).ids⌝) -∗
      promiseOkK γk id c (promiseUntilK τ0 t) := by
  iintro #Hw #Hg #Hs #Ht #Hnl
  iunfold promiseOkK
  iframe Hw
  isplitl
  · iexists τ0, t
    iframe Hs Ht
    ipureintro
    unfold promiseUntilK
    have hD' : ((γk.lt.D + sint.Z t * 1000000000 : Int) : Rat) =
        (γk.lt.D : Rat) + ((sint.Z t * 1000000000 : Int) : Rat) := by push_cast; rfl
    rw [hD']
    have hD0 : (0 : Rat) ≤ (γk.lt.D : Rat) := by exact_mod_cast hD
    unfold Clock.rho
    grind
  · iright
    iexists τ0, t
    iframe Hg Ht Hnl
    ipureintro
    rfl

/-! ### The close's construction (§4's three cases) -/

/-- **A close at an `Expired` seal** (§4, `promisesPastUpTo` at `revokeExpiredLease`): the lease `id`'s segment of
the epoch `ε ≥ c` is sealed at `xs`, with `xs.E ≤ τn`. A promise `(c', X)`, `c' ≤ c`:
- `c' = ε`, a refresh's token on `ε`'s lessor (`eo` names one): at most the seal (`hseg`, the lessor's `(seal)` and
  `(mono)`);
- `c' = ε`, the grant promise: at most the seal (`hgr`, the segment's `.grant` entry, Grant's post, and `(mono)`);
- `c' < ε`: (iii), the segment promoted (`ε`'s record at `τp ≤ τs` after the promise's registration, `stampOkK_rec`;
  #90 pg82, ruling 2: the τp form, the record made at the spend, before the start `τs`;
  L1 at the seal, `late_le_floor`, the lease's TTL the promise's, `httl`), or granted in `ε`, where no older promise
  exists (`hno`, `Wg` against the promise's witness (W), `promiseWitK`: #90 s23).
The lessor facts are hypotheses (r28-srv (3)); step 4 discharges them from `Expired`'s post and `lessorTimeInv`.
(#90 r29) The seal is of the segment `n`; `hseg` is the lessor's `lease.renewTok_le_seal` (tokens of the segment `n`),
and `hinc` (no token of the epoch in another segment: a re-grant of the id in the epoch, or a grant of an id live at
the epoch's start) is the server's, from its grant-once fact (r28-srv (6)). -/
theorem closeOkK_of_seal (γk : KVNames) (γs : ServerRaftNames) (γl : GName) (id c : w64) (ε n : Nat) (xs : lease.XEntry) (τn : Rat)
    (hcε : uint.nat c ≤ ε) (hE : xs.E ≤ τn) :
    ⊢ inv promoN (promoInvK (GF := GF) γk γs) -∗ ε ↪[γk.lt.eo]□ (some γl : Option GName) -∗
      (□ ∀ x : lease.XEntry, lease.renewTok γl id ε n x -∗ |={(⊤ : CoPset) \ ↑promiseN}=> ⌜x.E ≤ xs.E⌝) -∗
      (□ ∀ (n' : Nat) (x : lease.XEntry), ⌜n' ≠ n⌝ -∗ lease.renewTok γl id ε n' x -∗
        |={(⊤ : CoPset) \ ↑promiseN}=> False) -∗
      (□ ∀ (τ0 : Rat) (t : w64), id ↪[γk.lt.gs]□ τ0 -∗ ttlK γk id t -∗
        □ (∀ Pc : List EntryModel, monoListLbOwn γk.rlog Pc -∗ ⌜Pc.length < 2 ^ 64 → lastIsClaim γk Pc ε → id ∉ (kvLeases γk Pc).ids⌝) -∗
        |={(⊤ : CoPset) \ ↑promiseN}=> ⌜promiseUntilK τ0 t ≤ xs.E⌝) -∗
      ((∃ (cε : w64) (τp τs : Rat) (γl' : GName), ⌜uint.nat cε = ε ∧ lease.floorOk τs γk.lt.D xs ∧ τp ≤ τs⌝ ∗
          promoRecK γk cε τp γl' ∗
          □ (∀ t : w64, ttlK γk id t -∗ |={(⊤ : CoPset) \ ↑promiseN}=> ⌜xs.t = sint.Z t⌝)) ∨
        (□ ∀ c' : w64, ⌜uint.nat c' < ε⌝ -∗ promiseWitK γk id c' -∗ |={(⊤ : CoPset) \ ↑promiseN}=> False)) -∗
      closeOkK γk id c τn := by
  iintro #Hpr #He #Hseg #Hinc #Hgr #Hold
  iunfold closeOkK
  imodintro
  iintro %c' %X %hc' #Hp
  iunfold promiseOkK at Hp
  icases Hp with ⟨#Hw, ⟨%τ, %t, #Hs, #Ht, %hF⟩, #HS⟩
  have hc'c : uint.nat c' ≤ uint.nat c := by simp only [uint.Z, uint.nat] at hc' ⊢; omega
  by_cases hεc : uint.nat c' = ε
  · -- the same epoch: (S)
    icases HS with (⟨%γl', %n', %x, #He', #Htok, %hx⟩ | ⟨%τ0, %t0, #Hg, #Ht0, %hX, #Hnl⟩)
    · subst hεc
      ihave %Hγ := ghostMapElem_agree (uint.nat c') γk.lt.eo DFrac.discard DFrac.discard _ _ $$ He He'
      cases Hγ
      by_cases hn : n' = n
      · subst hn
        imod Hseg $$ %x Htok with %hxs
        imodintro
        ipureintro
        exact Rat.le_trans hx (Rat.le_trans hxs hE)
      imod Hinc $$ %n' %x %hn Htok with %hf
      exact hf.elim
    · subst hεc
      imod Hgr $$ %τ0 %t0 Hg Ht0 Hnl with %hg
      imodintro
      ipureintro
      rw [hX]
      exact Rat.le_trans hg hE
  · -- an older epoch: (F), (iii)
    have hlt : uint.nat c' < ε := by omega
    icases Hold with (⟨%cε, %τp, %τs, %γl', %hcε', #Hrec, #Httl⟩ | #Hno)
    · have hkc : uint.Z c' < uint.Z cε := by
        have h1 := hcε'.1
        simp only [uint.Z, uint.nat] at h1 hlt ⊢; omega
      imod (stampOkK_rec γk γs ((⊤ : CoPset) \ ↑promiseN) promoN_sub_promise c' cε τ τp γl' hkc) $$ Hpr Hs Hrec
        with %hτ
      imod Httl $$ %t Ht with %ht
      imodintro
      ipureintro
      have hx : X ≤ τ + ((γk.lt.D + xs.t * 1000000000 : Int) : Rat) / (1 + Clock.rho) := by rw [ht]; exact hF
      exact Rat.le_trans (lease.late_le_floor hx (Rat.le_trans hτ hcε'.2.2) hcε'.2.1) hE
    · imod Hno $$ %c' %hlt Hw with %hf
      exact hf.elim

end srv

section srvH
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- (#90 pg43, S7c; design `notes/lease-promise-ghost-s78.md` §1.1 (b)) **A KV-level reached time is the lessor's
`reachedBy`**: the mirror (instance-free, at the program's clock semantics) makes `realTimeLbK γk X` the extension's
bound (`clockTieInv_lower`). At a `HeapGS` (as `clockTieX_raiseH`), the invariants a weakest precondition over `hG`
eliminates. What `leasePromote` gives `Promote` of its claim's record (`claimSpend`'s). -/
theorem reachedBy_of_lbK (γk : KVNames) (E : CoPset) (hE : (↑leasetiming.clockTieN : CoPset) ⊆ E) (X : Rat) :
    ⊢ leasetiming.clockTieX (Gg := hG.goose_globalGS) γk -∗ realTimeLbK γk X -∗
      |={E}=> lease.reachedBy (GF := GF) X := by
  iintro #Hx #Hτ
  unfold leasetiming.clockTieX
  icases Hx with ⟨%S, %hok, %hX, -, #Hi⟩
  imod (leasetiming.clockTieInv_lower (Gg := hG.goose_globalGS) γk E hE X) $$ Hi Hτ with ⟨%n, #Hn, %hn⟩
  imodintro
  unfold lease.reachedBy
  iexists S, hok, hX, n
  iframe Hn
  ipureintro
  exact hn

end srvH

end EtcdGrove
end Perennial
