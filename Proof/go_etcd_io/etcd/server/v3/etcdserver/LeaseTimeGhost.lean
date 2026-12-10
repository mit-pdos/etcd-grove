/-
**The lease timing's server-side ghost** (lease timing stage B, step 3, #90; `notes/lease-stage-b.md` §1.3, §3, §4,
and "r28-srv" for where this file departs from them). Lean-first (no Rocq counterpart). Defs tier, **no users yet**:
nothing an existing spec reaches names anything here, so no fingerprint moves until step 4 wires it in.

- **Names.** `LeaseTimeNames` (the promotion records `pr`, the registrations `rg`, the epoch owners `eo`, the grant
  stamps `gs`), bundled with the KV names, the handover bound `D` and the cluster's minimum TTL `mt` as
  `LeaseTimeK` until step 4 adds `KVNames.lt` (§1.3; `D` and `mt` stay out of `KVNames`, §6 point 1).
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
  and `expiryEvKP_of_commit`, over `validUntilKP`/`expiryEvKP`, the forms `validUntilK`/`expiryEvK` take in step 4.
  (#90 s23) Every promise carries its witness (W), `promiseWitK` (a committed prefix of the promise's claim where the
  lease is live, its grant ids distinct), in `promiseOkK` and `validUntilUnderK`, so the law holds by definition
  (`promiseClaim_law_holds`, `Ok` the grant ids' `Nodup`); `srvWp`/`srvWg` carry the epoch's owner (`eo`) and the
  `Nodup`, and `closeOkK_of_seal`'s no-older-promise arm is stated over the witness.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- **The lease timing's server-level ghost names** (§1.3): one for the cluster. -/
structure LeaseTimeNames where
  /-- the promotion records, a ghost map `c ↦ (τ, γl)` (claim to the first reading's real time and the lessor). -/
  pr : GName
  /-- the registrations, a mono-list of `(τ, S)`: a real time and the claims recorded at the time. -/
  rg : GName
  /-- the epoch owners, a ghost map `ε ↦ Option GName` (owned `none`: the promote token; persistent `some γl`). -/
  eo : GName
  /-- the grant stamps, a ghost map `id ↦ τ0`, persistent. -/
  gs : GName

/-- **The lease timing's server-level context** (until step 4's `KVNames.lt`): the KV names, the lease timing's
names, the handover bound `D` (nanoseconds, `bootCfgOk`'s) and the cluster's minimum TTL `mt` (seconds), equal on
every member (§6, point 3). -/
structure LeaseTimeK where
  kv : KVNames
  lt : LeaseTimeNames
  D : Int
  mt : w64

/-- The promises' invariant's namespace. -/
def promiseN : Namespace := nroot .@ "lease_promise"
/-- The promotion records' invariant's namespace. -/
def promoN : Namespace := nroot .@ "lease_promo"

theorem promoN_sub_promise : (↑promoN : CoPset) ⊆ (⊤ : CoPset) \ ↑promiseN := by
  intro x hx
  exact CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, fun hp =>
    ndot_ne_disjoint nroot (show "lease_promo" ≠ "lease_promise" by decide) x ⟨hx, hp⟩⟩

/-- **A promise**, `τ0 + t·10⁹/(1+ρ)`: a request sent at real time `τ0` or later, answered with TTL `t` seconds
(`etcd_dist.promiseUntil`'s value, in the lessor mints' form). -/
def promiseUntilK (τ0 : Rat) (t : w64) : Rat :=
  τ0 + ((sint.Z t * 1000000000 : Int) : Rat) / (1 + Clock.rho)

/-! ### The promises' events -/

/-- **An event of a lease's promise list**: `(false, c, X)` a promise until `X` under the claim `c`; `(true, c, τn)` a
close: every promise under a claim `≤ c` is at most `τn`. -/
abbrev PEv := Bool × w64 × Rat

/-- **No promise above a close it is under** (prefix-closed: every lower bound carries it). -/
def pevOk (ps : List PEv) : Prop :=
  ∀ (c c' : w64) (τ X : Rat), (true, c, τ) ∈ ps → (false, c', X) ∈ ps → uint.Z c' ≤ uint.Z c → X ≤ τ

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

/-! ### The client-facing promise vocabulary -/

/-- **(W), a promise's witness** (#90 s23, `tmp/s23-plan.md` §3; r28-srv (4)'s `Ok` fixed): a committed prefix `P` (a
lower bound of the requested log) whose latest claim is `c`, at which the lease `id` is live, and whose revocable-mode
grant ids are distinct (`kv_grantIds_nodup`'s fact, which the minter takes from the KV invariant). Every promise
carries it (`promiseOkK`, `validUntilUnderK`), so `promiseClaim.law` holds by definition (`promiseClaim_law_holds`). -/
def promiseWitK (γk : KVNames) (id c : w64) : IProp GF :=
  iprop(∃ P : List EntryModel, monoListLbOwn γk.rlog P ∗
    ⌜kvClaim γk P = c ∧ id ∈ (kvLeases γk P).ids ∧ (logRevGrantIds γk.lm P).Nodup⌝)

instance promiseWitK_persistent (γk : KVNames) (id c : w64) : Persistent (promiseWitK (GF := GF) γk id c) := by
  unfold promiseWitK; infer_instance

/-- **Lease `id` is promised valid until real time `X`, under the claim `c`** (persistent; the ledger of 2026-12-08,
"the expiry evidence is made in two halves"): the lease's promise list, named at `id` in `γk.lp`, has a lower bound
holding the promise, with no promise above a close it is under (`pevOk`); (#90 s23) and the promise's witness (W). -/
def validUntilUnderK (γk : KVNames) (id c : w64) (X : Rat) : IProp GF :=
  iprop((∃ (γp : GName) (ps : List PEv), id ↪[γk.lp]□ γp ∗ monoListLbOwn γp ps ∗ ⌜(false, c, X) ∈ ps ∧ pevOk ps⌝) ∗
    promiseWitK γk id c)

instance validUntilUnderK_persistent (γk : KVNames) (id c : w64) (X : Rat) :
    Persistent (validUntilUnderK (GF := GF) γk id c X) := by
  unfold validUntilUnderK; infer_instance

/-- **Some promise of lease `id` is `X`** (persistent): the form `validUntilK` takes in step 4. -/
def validUntilKP (γk : KVNames) (id : w64) (X : Rat) : IProp GF :=
  iprop(∃ c : w64, validUntilUnderK γk id c X)

instance validUntilKP_persistent (γk : KVNames) (id : w64) (X : Rat) :
    Persistent (validUntilKP (GF := GF) γk id X) := by
  unfold validUntilKP; infer_instance

/-- **The expiry evidence of lease `id`** over `validUntilKP` (persistent): `expiryEvK`'s form in step 4. -/
def expiryEvKP (γk : KVNames) (id : w64) : IProp GF :=
  iprop(□ ∀ X : Rat, validUntilKP γk id X -∗ realTimeLbK γk X)

instance expiryEvKP_persistent (γk : KVNames) (id : w64) : Persistent (expiryEvKP (GF := GF) γk id) := by
  unfold expiryEvKP; infer_instance

/-- **Every promise of lease `id` under a claim `≤ c` is past** (persistent; the ledger of 2026-12-08): what an
expiry revocation's proposal carries to its commit. -/
def promisesPastUpTo (γk : KVNames) (id c : w64) : IProp GF :=
  iprop(□ ∀ (c' : w64) (X : Rat), ⌜uint.Z c' ≤ uint.Z c⌝ -∗ validUntilUnderK γk id c' X -∗ realTimeLbK γk X)

instance promisesPastUpTo_persistent (γk : KVNames) (id c : w64) :
    Persistent (promisesPastUpTo (GF := GF) γk id c) := by
  unfold promisesPastUpTo; infer_instance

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
theorem expiryEvKP_of_commit (γk : KVNames) (Ok : List EntryModel → Prop) (id c : w64) (L₀ : List EntryModel)
    (e : EntryModel) (hpc : promiseClaim.law (GF := GF) γk Ok) (_hc : kvClaim γk L₀ = c)
    (hmono : ∀ P, P <+: L₀ → uint.Z (kvClaim γk P) ≤ uint.Z c)
    (hgone : ∀ P, L₀ ++ [e] <+: P → Ok P → id ∉ (kvLeases γk P).ids) :
    monoListLbOwn (GF := GF) γk.rlog (L₀ ++ [e]) ∗ promisesPastUpTo γk id c ⊢ expiryEvKP γk id := by
  iintro ⟨#Hlb, #Hp⟩
  iunfold expiryEvKP
  imodintro
  iintro %X #Hv
  iunfold validUntilKP at Hv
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

/-! ### The promotion records (§1.3) -/

/-- **The promotion records' invariant** (§1.3): the records `R` (`c ↦ (τ, γl)`, each made inside a clock read at
`Promote`'s first reading: real time had reached `τ`, the claim's owner is `γl`, the claim committed) and the
registrations `G` (each a real time reached and the claims recorded then); a record not among a registration's
claims was made after it. -/
def promoInvK (Γ : LeaseTimeK) : IProp GF :=
  iprop(∃ (R : GMap w64 (Rat × GName)) (G : List (Rat × List w64)),
    ghostMapAuth Γ.lt.pr 1 R ∗ monoListAuthOwn Γ.lt.rg 1 G ∗
    ([∗map] c ↦ r ∈ R, realTimeLbK Γ.kv r.1 ∗ uint.nat c ↪[Γ.lt.eo]□ (some r.2 : Option GName) ∗
      ∃ P : List EntryModel, monoListLbOwn Γ.kv.rlog P ∗ ⌜kvClaim Γ.kv P = c⌝) ∗
    ([∗list] g ∈ G, realTimeLbK Γ.kv g.1) ∗
    ⌜∀ g ∈ G, ∀ (c : w64) (r : Rat × GName), R.lookup c = some r → c ∉ g.2 → g.1 ≤ r.1⌝)

/-- **The claim `c`'s promotion record**: its first reading's real time `τ`, its lessor `γl` (persistent). -/
def promoRecK (Γ : LeaseTimeK) (c : w64) (τ : Rat) (γl : GName) : IProp GF := c ↪[Γ.lt.pr]□ (τ, γl)

instance promoRecK_persistent (Γ : LeaseTimeK) (c : w64) (τ : Rat) (γl : GName) :
    Persistent (promoRecK (GF := GF) Γ c τ γl) := by
  unfold promoRecK; infer_instance

/-- **A registered real time `τ`, validated for the claim `k`** (persistent): every record existing at the
registration is of a claim `≤ k`, so every record of a claim `> k` was made later, at a real time `≥ τ`. -/
def stampOkK (Γ : LeaseTimeK) (k : w64) (τ : Rat) : IProp GF :=
  iprop(∃ (i : Nat) (S : List w64), monoListIdxOwn Γ.lt.rg i ((τ, S) : Rat × List w64) ∗
    ⌜∀ c ∈ S, uint.Z c ≤ uint.Z k⌝)

instance stampOkK_persistent (Γ : LeaseTimeK) (k : w64) (τ : Rat) : Persistent (stampOkK (GF := GF) Γ k τ) := by
  unfold stampOkK; infer_instance

theorem stampOkK_mono (Γ : LeaseTimeK) {k k' : w64} (τ : Rat) (h : uint.Z k ≤ uint.Z k') :
    stampOkK (GF := GF) Γ k τ ⊢ stampOkK Γ k' τ := by
  iintro Hs
  iunfold stampOkK at Hs
  iunfold stampOkK
  icases Hs with ⟨%i, %S, Hi, %hS⟩
  iexists i, S
  iframe Hi
  ipureintro
  exact fun c hc => Int.le_trans (hS c hc) h

/-- **(iii)'s `τ ≤ τs`** (§1.3): a registration validated for `k` precedes every record of a later claim. -/
theorem stampOkK_rec (Γ : LeaseTimeK) (E : CoPset) (hE : ↑promoN ⊆ E) (k c : w64) (τ τp : Rat) (γl : GName)
    (hkc : uint.Z k < uint.Z c) :
    ⊢ inv promoN (promoInvK (GF := GF) Γ) -∗ stampOkK Γ k τ -∗ promoRecK Γ c τp γl -∗ |={E}=> ⌜τ ≤ τp⌝ := by
  iintro #Hinv #Hs #Hr
  iinv Hinv with Hi Hclose
  all_goals (try exact hE)
  iunfold promoInvK at Hi
  icases Hi with ⟨%R, %G, >HR, >HG, Hm, Hg, >%hinv⟩
  iunfold promoRecK at Hr
  ihave %HRc := ghost_map_lookup $$ HR Hr
  iunfold stampOkK at Hs
  icases Hs with ⟨%i, %S, #Hi, %hS⟩
  ihave %HGi := mono_list_auth_idx_lookup Γ.lt.rg 1 G i ((τ, S) : Rat × List w64) $$ HG Hi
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

/-! ### The promises' invariant (§1.3) -/

/-- **The TTL of lease `id` is `t`** (persistent): at a committed prefix the lease is live with the requested TTL
`tr`, which the lessors clamp to the cluster's minimum (`grantTTL`, equal on every member, §6 point 3). -/
def ttlK (Γ : LeaseTimeK) (id t : w64) : IProp GF :=
  iprop(∃ (P : List EntryModel) (tr : w64), monoListLbOwn Γ.kv.rlog P ∗
    ⌜(id, tr) ∈ kvLeases Γ.kv P ∧ t = lease.grantTTL Γ.mt tr⌝)

instance ttlK_persistent (Γ : LeaseTimeK) (id t : w64) : Persistent (ttlK (GF := GF) Γ id t) := by
  unfold ttlK; infer_instance

/-- **What a promise `(c, X)` of lease `id` is below** (§1.3, persistent): (#90 s23) its witness (W), `promiseWitK`;
(F) a registered time's floor, validated for `c`, at the lease's TTL; (S) a refresh's token of the epoch `c` on `c`'s
lessor (by `eo`), or the grant promise with its stamp. -/
def promiseOkK (Γ : LeaseTimeK) (id c : w64) (X : Rat) : IProp GF :=
  iprop(promiseWitK Γ.kv id c ∗ (∃ (τ : Rat) (t : w64), stampOkK Γ c τ ∗ ttlK Γ id t ∗
      ⌜X ≤ τ + ((Γ.D + sint.Z t * 1000000000 : Int) : Rat) / (1 + Clock.rho)⌝) ∗
    ((∃ (γl : GName) (n : Nat) (x : lease.XEntry), uint.nat c ↪[Γ.lt.eo]□ (some γl : Option GName) ∗
        lease.renewTok γl id (uint.nat c) n x ∗ ⌜X ≤ x.E⌝) ∨
      (∃ (τ0 : Rat) (t : w64), id ↪[Γ.lt.gs]□ τ0 ∗ ttlK Γ id t ∗ ⌜X = promiseUntilK τ0 t⌝)))

instance promiseOkK_persistent (Γ : LeaseTimeK) (id c : w64) (X : Rat) :
    Persistent (promiseOkK (GF := GF) Γ id c X) := by
  unfold promiseOkK; infer_instance

/-- **What a close `(c, τn)` of lease `id` guarantees** (persistent): every promise under a claim `≤ c` is at most
`τn`, outside the promises' invariant (r28-srv (1): checked when a promise is appended after the close). -/
def closeOkK (Γ : LeaseTimeK) (id c : w64) (τn : Rat) : IProp GF :=
  iprop(□ ∀ (c' : w64) (X : Rat), ⌜uint.Z c' ≤ uint.Z c⌝ -∗ promiseOkK Γ id c' X -∗
    |={(⊤ : CoPset) \ ↑promiseN}=> ⌜X ≤ τn⌝)

instance closeOkK_persistent (Γ : LeaseTimeK) (id c : w64) (τn : Rat) :
    Persistent (closeOkK (GF := GF) Γ id c τn) := by
  unfold closeOkK; infer_instance

/-- **An event's justification**: a promise's `promiseOkK`; a close's reached time and guarantee. -/
def pevOkK (Γ : LeaseTimeK) (id : w64) (p : PEv) : IProp GF :=
  match p.1 with
  | true => iprop(realTimeLbK Γ.kv p.2.2 ∗ closeOkK Γ id p.2.1 p.2.2)
  | false => promiseOkK Γ id p.2.1 p.2.2

theorem pevOkK_promise (Γ : LeaseTimeK) (id c : w64) (X : Rat) :
    pevOkK (GF := GF) Γ id (false, c, X) = promiseOkK Γ id c X := rfl

theorem pevOkK_close (Γ : LeaseTimeK) (id c : w64) (τ : Rat) :
    pevOkK (GF := GF) Γ id (true, c, τ) = iprop(realTimeLbK Γ.kv τ ∗ closeOkK Γ id c τ) := rfl

instance pevOkK_persistent (Γ : LeaseTimeK) (id : w64) (p : PEv) : Persistent (pevOkK (GF := GF) Γ id p) := by
  unfold pevOkK; split <;> infer_instance

/-- **The promises' invariant** (§1.3, O2): `γk.lp`'s authority, and per lease id its event list, each event
justified, with no promise above a close it is under. -/
def promiseInvK (Γ : LeaseTimeK) : IProp GF :=
  iprop(∃ Lm : GMap w64 GName, ghostMapAuth Γ.kv.lp 1 Lm ∗
    [∗map] id ↦ γp ∈ Lm, id ↪[Γ.kv.lp]□ γp ∗ ∃ ps : List PEv, monoListAuthOwn γp 1 ps ∗ ⌜pevOk ps⌝ ∗
      [∗list] q ∈ ps, pevOkK Γ id q)

/-- Two justified events are related (a promise is at most every close it is under). -/
theorem pev_pair (Γ : LeaseTimeK) (id : w64) (p q : PEv) :
    ⊢ pevOkK (GF := GF) Γ id p -∗ pevOkK Γ id q -∗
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
theorem pev_against (Γ : LeaseTimeK) (id : w64) (p : PEv) (ps : List PEv) :
    ⊢ pevOkK (GF := GF) Γ id p -∗ ([∗list] q ∈ ps, pevOkK Γ id q) -∗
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
    imod (pev_pair Γ id p q) $$ Hp Hq with %h1
    imod ih $$ Hp Hl with %h2
    imodintro
    ipureintro
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h1
    · exact h2 r hr

/-- **An append to lease `id`'s promise list** (a promise or a close), justified: checked against every event
already there (a later credit strips the invariant's `▷` off their justifications). -/
theorem pev_append (Γ : LeaseTimeK) (id : w64) (p : PEv) :
    ⊢ inv promiseN (promiseInvK (GF := GF) Γ) -∗ £ 1 -∗ pevOkK Γ id p -∗
      |={⊤}=> ∃ (γp : GName) (ps : List PEv), id ↪[Γ.kv.lp]□ γp ∗ monoListLbOwn γp ps ∗ ⌜p ∈ ps ∧ pevOk ps⌝ := by
  iintro #Hinv Hlc #Hp
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := (⊤ : CoPset) \ ↑promiseN) $$ Hlc Hi with Hi
  iunfold promiseInvK at Hi
  icases Hi with ⟨%Lm, HA, Hm⟩
  cases hl : Lm.lookup id with
  | none =>
    imod (mono_list_own_alloc (GF := GF) ([p] : List PEv)) with ⟨%γp, Ha, #Hlb⟩
    imod (ghost_map_insert_persist (GF := GF) (γ := Γ.kv.lp) id γp hl) $$ HA with ⟨HA, #He⟩
    imod Hclose $$ [HA Hm Ha] with -
    · inext
      iunfold promiseInvK
      iexists Lm.insert id γp
      iframe HA
      iapply (BigSepM.bigSepM_insert (Φ := fun i γ => iprop(i ↪[Γ.kv.lp]□ γ ∗ ∃ ps : List PEv,
        monoListAuthOwn (GF := GF) γ 1 ps ∗ ⌜pevOk ps⌝ ∗ [∗list] q ∈ ps, pevOkK Γ i q)) hl).2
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
    icases (BigSepM.bigSepM_lookup_acc (Φ := fun i γ => iprop(i ↪[Γ.kv.lp]□ γ ∗ ∃ ps : List PEv,
        monoListAuthOwn (GF := GF) γ 1 ps ∗ ⌜pevOk ps⌝ ∗ [∗list] q ∈ ps, pevOkK Γ i q)) hl).1 $$ Hm with
      ⟨⟨#He, %ps, Ha, %hok, #Hl⟩, Hback⟩
    imod (pev_against Γ id p ps) $$ Hp Hl with %hrel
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
theorem promiseK_mint (Γ : LeaseTimeK) (id c : w64) (X : Rat) :
    ⊢ inv promiseN (promiseInvK (GF := GF) Γ) -∗ £ 1 -∗ promiseOkK Γ id c X -∗
      |={⊤}=> validUntilUnderK Γ.kv id c X := by
  iintro #Hinv Hlc #Hp
  ihave #Hw : promiseWitK (GF := GF) Γ.kv id c $$ [Hp]
  · iunfold promiseOkK at Hp
    icases Hp with ⟨#Hw, -⟩
    iexact Hw
  rw [← pevOkK_promise]
  imod (pev_append Γ id (false, c, X)) $$ Hinv Hlc Hp with ⟨%γp, %ps, #He, #Hlb, %hps⟩
  imodintro
  iunfold validUntilUnderK
  iframe Hw
  iexists γp, ps
  iframe He Hlb
  ipureintro
  exact hps

/-- **A close's mint** (§4, `promisesPastUpTo`'s construction): a justified close becomes `closedK`. -/
theorem closedK_mint (Γ : LeaseTimeK) (id c : w64) (τn : Rat) :
    ⊢ inv promiseN (promiseInvK (GF := GF) Γ) -∗ £ 1 -∗ realTimeLbK Γ.kv τn -∗ closeOkK Γ id c τn -∗
      |={⊤}=> closedK Γ.kv id c τn := by
  iintro #Hinv Hlc #Ht #Hc
  ihave #Hp : pevOkK (GF := GF) Γ id (true, c, τn) $$ [Ht Hc]
  · rw [pevOkK_close]; iframe Ht Hc
  imod (pev_append Γ id (true, c, τn)) $$ Hinv Hlc Hp with ⟨%γp, %ps, #He, #Hlb, %hps⟩
  imodintro
  iunfold closedK
  iframe Ht
  iexists γp, ps
  iframe He Hlb
  ipureintro
  exact hps

/-- **`promisesPastUpTo` from a justified close** (§4). -/
theorem promisesPastUpTo_mint (Γ : LeaseTimeK) (id c : w64) (τn : Rat) :
    ⊢ inv promiseN (promiseInvK (GF := GF) Γ) -∗ £ 1 -∗ realTimeLbK Γ.kv τn -∗ closeOkK Γ id c τn -∗
      |={⊤}=> promisesPastUpTo Γ.kv id c := by
  iintro #Hinv Hlc #Ht #Hc
  imod (closedK_mint Γ id c τn) $$ Hinv Hlc Ht Hc with #Hcl
  imodintro
  iapply (promisesPastUpTo_of_closed Γ.kv id c τn)
  iexact Hcl

/-! ### The server's saved predicates (§1.3) -/

/-- **The ids `ids` are live at the epoch `ε` of the lessor `γl`** (`W`, §1.3 [M2]): `ε`'s owner is `γl`, and at a
committed prefix whose latest claim is `ε` every id of `ids` is live. -/
def srvW (Γ : LeaseTimeK) (γl : GName) (ids : List w64) (ε : Nat) : IProp GF :=
  iprop(ε ↪[Γ.lt.eo]□ (some γl : Option GName) ∗ ∃ P : List EntryModel, monoListLbOwn Γ.kv.rlog P ∗
    ⌜uint.nat (kvClaim Γ.kv P) = ε ∧ ∀ id ∈ ids, id ∈ (kvLeases Γ.kv P).ids⌝)

instance srvW_persistent (Γ : LeaseTimeK) (γl : GName) (ids : List w64) (ε : Nat) :
    Persistent (srvW (GF := GF) Γ γl ids ε) := by
  unfold srvW; infer_instance

/-- `W` holds of fewer ids (the lessor's `wvLaw`, [L3]). -/
theorem srvW_mono (Γ : LeaseTimeK) (γl : GName) {ids ids' : List w64} (ε : Nat) (h : ∀ x ∈ ids', x ∈ ids) :
    srvW (GF := GF) Γ γl ids ε ⊢ srvW Γ γl ids' ε := by
  iintro Hw
  iunfold srvW at Hw
  icases Hw with ⟨He, %P, HP, %hP⟩
  iunfold srvW
  iframe He
  iexists P
  iframe HP
  ipureintro
  exact ⟨hP.1, fun id hid => hP.2 id (h id hid)⟩

/-- **The prefix `P` ends with the claim `ε`'s entry**: its latest claim is `ε`, the one before it `ε - 1`. -/
def lastIsClaim (γk : KVNames) (P : List EntryModel) (ε : Nat) : Prop :=
  uint.nat (kvClaim γk P) = ε ∧ ∃ (P' : List EntryModel) (e : EntryModel), P = P' ++ [e] ∧
    uint.nat (kvClaim γk P') + 1 = ε

/-- **`id` was live when the epoch `ε` began** (`Wp`, §1.3); (#90 s23, `tmp/s23-plan.md` §4) with `ε`'s owner, so that
`Expired`'s payload names the sealed epoch's lessor (`closeOkK_of_seal`'s `eo`), and the prefix's grant ids distinct
(`hinc`, the grant-once argument). -/
def srvWp (Γ : LeaseTimeK) (γl : GName) (id : w64) (ε : Nat) : IProp GF :=
  iprop(ε ↪[Γ.lt.eo]□ (some γl : Option GName) ∗ ∃ P : List EntryModel, monoListLbOwn Γ.kv.rlog P ∗
    ⌜lastIsClaim Γ.kv P ε ∧ id ∈ (kvLeases Γ.kv P).ids ∧ (logRevGrantIds Γ.kv.lm P).Nodup⌝)

instance srvWp_persistent (Γ : LeaseTimeK) (γl : GName) (id : w64) (ε : Nat) :
    Persistent (srvWp (GF := GF) Γ γl id ε) := by
  unfold srvWp; infer_instance

/-- **`id` was granted after the epoch `ε` began** (`Wg`, §1.3): not live at the prefix ending with `ε`'s claim,
live at a later prefix of the same claim, with its grant stamp; (#90 s23) with `ε`'s owner and the prefix's grant ids
distinct, as `srvWp`. -/
def srvWg (Γ : LeaseTimeK) (γl : GName) (id : w64) (ε : Nat) : IProp GF :=
  iprop(ε ↪[Γ.lt.eo]□ (some γl : Option GName) ∗ (∃ (P Pc : List EntryModel), monoListLbOwn Γ.kv.rlog P ∗
      ⌜uint.nat (kvClaim Γ.kv P) = ε ∧ Pc <+: P ∧ lastIsClaim Γ.kv Pc ε ∧ id ∉ (kvLeases Γ.kv Pc).ids ∧
        id ∈ (kvLeases Γ.kv P).ids ∧ (logRevGrantIds Γ.kv.lm P).Nodup⌝) ∗
    ∃ τ0 : Rat, id ↪[Γ.lt.gs]□ τ0)

instance srvWg_persistent (Γ : LeaseTimeK) (γl : GName) (id : w64) (ε : Nat) :
    Persistent (srvWg (GF := GF) Γ γl id ε) := by
  unfold srvWg; infer_instance

/-- The server's three predicates satisfy the lessor's law (`NewLessor`'s pin, `lessorTimePins`). -/
theorem srv_wvLaw (Γ : LeaseTimeK) :
    lease.wvLaw (GF := GF) (lease.wvPred (srvW Γ) (srvWp Γ) (srvWg Γ)) := by
  intro γ ids ids' ε h
  exact srvW_mono Γ γ ε h

/-! ### The server's mints (§3) -/

/-- **`renewMint`, the server's side** (§3): `Renew`'s refresh token of the epoch `ε` (owned by `γl`, `eo`), at least
the acknowledged promise, and the acknowledgement's registration validated for a claim `≤ ε` with the send time
within `D/(1+ρ)` of it: the promise is justified. -/
theorem promiseOkK_renew (Γ : LeaseTimeK) (γl : GName) (id ε claim : w64) (n : Nat) (x : lease.XEntry) (τ0 τc : Rat)
    (t : w64)
    (hcl : uint.Z claim ≤ uint.Z ε) (hx : promiseUntilK τ0 t ≤ x.E)
    (hack : τ0 ≤ τc + (Γ.D : Rat) / (1 + Clock.rho)) :
    ⊢ promiseWitK Γ.kv id ε -∗ uint.nat ε ↪[Γ.lt.eo]□ (some γl : Option GName) -∗
      lease.renewTok (GF := GF) γl id (uint.nat ε) n x -∗
      stampOkK Γ claim τc -∗ ttlK Γ id t -∗ promiseOkK Γ id ε (promiseUntilK τ0 t) := by
  iintro #Hw #He #Htok #Hs #Ht
  iunfold promiseOkK
  iframe Hw
  isplitl
  · iexists τc, t
    ihave #Hs' := stampOkK_mono Γ τc hcl $$ Hs
    iframe Hs' Ht
    ipureintro
    unfold promiseUntilK
    have hD : ((Γ.D + sint.Z t * 1000000000 : Int) : Rat) =
        (Γ.D : Rat) + ((sint.Z t * 1000000000 : Int) : Rat) := by push_cast; rfl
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
theorem promiseOkK_grant (Γ : LeaseTimeK) (id c : w64) (τ0 : Rat) (t : w64) (hD : 0 ≤ Γ.D) :
    ⊢ promiseWitK Γ.kv id c -∗ id ↪[Γ.lt.gs]□ τ0 -∗ stampOkK (GF := GF) Γ c τ0 -∗ ttlK Γ id t -∗
      promiseOkK Γ id c (promiseUntilK τ0 t) := by
  iintro #Hw #Hg #Hs #Ht
  iunfold promiseOkK
  iframe Hw
  isplitl
  · iexists τ0, t
    iframe Hs Ht
    ipureintro
    unfold promiseUntilK
    have hD' : ((Γ.D + sint.Z t * 1000000000 : Int) : Rat) =
        (Γ.D : Rat) + ((sint.Z t * 1000000000 : Int) : Rat) := by push_cast; rfl
    rw [hD']
    have hD0 : (0 : Rat) ≤ (Γ.D : Rat) := by exact_mod_cast hD
    unfold Clock.rho
    grind
  · iright
    iexists τ0, t
    iframe Hg Ht
    ipureintro
    rfl

/-! ### The close's construction (§4's three cases) -/

/-- **A close at an `Expired` seal** (§4, `promisesPastUpTo` at `revokeExpiredLease`): the lease `id`'s segment of
the epoch `ε ≥ c` is sealed at `xs`, with `xs.E ≤ τn`. A promise `(c', X)`, `c' ≤ c`:
- `c' = ε`, a refresh's token on `ε`'s lessor (`eo` names one): at most the seal (`hseg`, the lessor's `(seal)` and
  `(mono)`);
- `c' = ε`, the grant promise: at most the seal (`hgr`, the segment's `.grant` entry, Grant's post, and `(mono)`);
- `c' < ε`: (iii), the segment promoted (`ε`'s record at `τs` after the promise's registration, `stampOkK_rec`;
  L1 at the seal, `late_le_floor`, the lease's TTL the promise's, `httl`), or granted in `ε`, where no older promise
  exists (`hno`, `Wg` against the promise's witness (W), `promiseWitK`: #90 s23).
The lessor facts are hypotheses (r28-srv (3)); step 4 discharges them from `Expired`'s post and `lessorTimeInv`.
(#90 r29) The seal is of the segment `n`; `hseg` is the lessor's `lease.renewTok_le_seal` (tokens of the segment `n`),
and `hinc` (no token of the epoch in another segment: a re-grant of the id in the epoch, or a grant of an id live at
the epoch's start) is the server's, from its grant-once fact (r28-srv (6)). -/
theorem closeOkK_of_seal (Γ : LeaseTimeK) (γl : GName) (id c : w64) (ε n : Nat) (xs : lease.XEntry) (τn : Rat)
    (hcε : uint.nat c ≤ ε) (hE : xs.E ≤ τn) :
    ⊢ inv promoN (promoInvK (GF := GF) Γ) -∗ ε ↪[Γ.lt.eo]□ (some γl : Option GName) -∗
      (□ ∀ x : lease.XEntry, lease.renewTok γl id ε n x -∗ |={(⊤ : CoPset) \ ↑promiseN}=> ⌜x.E ≤ xs.E⌝) -∗
      (□ ∀ (n' : Nat) (x : lease.XEntry), ⌜n' ≠ n⌝ -∗ lease.renewTok γl id ε n' x -∗
        |={(⊤ : CoPset) \ ↑promiseN}=> False) -∗
      (□ ∀ (τ0 : Rat) (t : w64), id ↪[Γ.lt.gs]□ τ0 -∗ ttlK Γ id t -∗
        |={(⊤ : CoPset) \ ↑promiseN}=> ⌜promiseUntilK τ0 t ≤ xs.E⌝) -∗
      ((∃ (cε : w64) (τs : Rat) (γl' : GName), ⌜uint.nat cε = ε ∧ lease.floorOk τs Γ.D xs⌝ ∗
          promoRecK Γ cε τs γl' ∗ □ (∀ t : w64, ttlK Γ id t -∗ ⌜xs.t = sint.Z t⌝)) ∨
        (□ ∀ c' : w64, ⌜uint.nat c' < ε⌝ -∗ promiseWitK Γ.kv id c' -∗ False)) -∗
      closeOkK Γ id c τn := by
  iintro #Hpr #He #Hseg #Hinc #Hgr #Hold
  iunfold closeOkK
  imodintro
  iintro %c' %X %hc' #Hp
  iunfold promiseOkK at Hp
  icases Hp with ⟨#Hw, ⟨%τ, %t, #Hs, #Ht, %hF⟩, #HS⟩
  have hc'c : uint.nat c' ≤ uint.nat c := by simp only [uint.Z, uint.nat] at hc' ⊢; omega
  by_cases hεc : uint.nat c' = ε
  · -- the same epoch: (S)
    icases HS with (⟨%γl', %n', %x, #He', #Htok, %hx⟩ | ⟨%τ0, %t0, #Hg, #Ht0, %hX⟩)
    · subst hεc
      ihave %Hγ := ghostMapElem_agree (uint.nat c') Γ.lt.eo DFrac.discard DFrac.discard _ _ $$ He He'
      cases Hγ
      by_cases hn : n' = n
      · subst hn
        imod Hseg $$ %x Htok with %hxs
        imodintro
        ipureintro
        exact Rat.le_trans hx (Rat.le_trans hxs hE)
      imod Hinc $$ %n' %x %hn Htok with %hf
      exact hf.elim
    · imod Hgr $$ %τ0 %t0 Hg Ht0 with %hg
      imodintro
      ipureintro
      rw [hX]
      exact Rat.le_trans hg hE
  · -- an older epoch: (F), (iii)
    have hlt : uint.nat c' < ε := by omega
    icases Hold with (⟨%cε, %τs, %γl', %hcε', #Hrec, #Httl⟩ | #Hno)
    · have hkc : uint.Z c' < uint.Z cε := by
        have h1 := hcε'.1
        simp only [uint.Z, uint.nat] at h1 hlt ⊢; omega
      imod (stampOkK_rec Γ ((⊤ : CoPset) \ ↑promiseN) promoN_sub_promise c' cε τ τs γl' hkc) $$ Hpr Hs Hrec
        with %hτ
      ihave %ht := Httl $$ %t Ht
      imodintro
      ipureintro
      have hx : X ≤ τ + ((Γ.D + xs.t * 1000000000 : Int) : Rat) / (1 + Clock.rho) := by rw [ht]; exact hF
      exact Rat.le_trans (lease.late_le_floor hx hτ hcε'.2) hE
    · ihave %hf := Hno $$ %c' %hlt Hw
      exact hf.elim

end srv

end EtcdGrove
end Perennial
