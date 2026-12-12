/-
**The lease timing's server-side invariants** (#90, the promise ghost's S4, 2026-12-10): the definitions the KV
invariant's lease-timing conjunct (`leaseTimeInvK`, in `kvInv`) is written in, moved down from `LeaseTimeGhost.lean`
(names and statements unchanged; CLAUDE.md "Import tiers": a definition a lower module needs moves down): the
promises' invariant `promiseInvK` (`γk.lp`'s authority, per lease id its event list, each event justified) and the
promotion records' invariant `promoInvK` (`γk.lt.pr`'s and `γk.lt.rg`'s authorities), with what they are written in
(`promiseUntilK`, `promoRecK`, `stampOkK`, `ttlK`, `promiseOkK`, `closeOkK`, `pevOkK`; `PEv`, `pevOk` and
`promiseWitK` moved on down to `InvRequest.lean` with `validUntilUnderK`, #90 pg47, S8a). Their lemmas, the mints and the server's saved predicates stay in `LeaseTimeGhost.lean`.

Clock-free: the clock mirror (`clockTieInv`, `ClockMirror.lean`) is not part of `kvInv` (coordinator-E, #84
7586648442): it needs the clock extension's instances, which `kvInv` does not take; it is a separate persistent fact
the clock-reading lease paths take. (S6) The epoch owners' invariant `eoInvK` (`γk.lt.eo`, `γk.lt.sp`: a conjunct of
the KV invariant's body, beside the claim arm that mints its tokens, `notes/lease-promise-ghost-s6.md`), with what it
is written in (`claimsOf`, `promoTok`, `eoSpent`, `eoSlot`) and the spenders' pieces (`spRight`, `spRow`). Not yet
here: the grant stamps' authority (`γk.lt.gs`, S8).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClockMirror
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- The promises' invariant's namespace. -/
def promiseN : Namespace := nroot .@ "lease_promise"
/-- The promotion records' invariant's namespace. -/
def promoN : Namespace := nroot .@ "lease_promo"

section srv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The promotion records' invariant** (§1.3): the records `R` (`c ↦ (τ, γl)`, each made inside a clock read at
`Promote`'s first reading: real time had reached `τ`, the claim's owner is `γl`, the claim committed) and the
registrations `G` (each a real time reached and the claims recorded then); a record not among a registration's
claims was made after it. (#90 pg31, T1″ (A), coordinator-E #84 7599471811) Each record's prefix is committed, a
lower bound of the member's committed log (`srvRLogLb γs`, `γs` the member's raft names, the KV invariant's `γ`):
what a linearizable read covers (`appliedPrefixLb_of_reads`). (#90 pg42, coordinator-E #84 7602833783, ruling 2) The
committed prefix `P` and a lower bound `Pr` of the requested log, tied by `srvEqv` (the requested log has no filler or
empty entry, the committed one has every leader's: no one list is both in general). -/
def promoInvK (γk : KVNames) (γs : ServerRaftNames) : IProp GF :=
  iprop(∃ (R : GMap w64 (Rat × GName)) (G : List (Rat × List w64)),
    ghostMapAuth γk.lt.pr 1 R ∗ monoListAuthOwn γk.lt.rg 1 G ∗
    ([∗map] c ↦ r ∈ R, realTimeLbK γk r.1 ∗ uint.nat c ↪[γk.lt.eo]□ (some r.2 : Option GName) ∗
      ∃ P Pr : List EntryModel, monoListLbOwn γk.rlog Pr ∗ srvRLogLb γs P ∗ ⌜srvEqv γs P Pr ∧ kvClaim γk P = c⌝) ∗
    ([∗list] g ∈ G, realTimeLbK γk g.1) ∗
    ⌜∀ g ∈ G, ∀ (c : w64) (r : Rat × GName), R.lookup c = some r → c ∉ g.2 → g.1 ≤ r.1⌝)

/-- **The claim `c`'s promotion record**: its first reading's real time `τ`, its lessor `γl` (persistent). -/
def promoRecK (γk : KVNames) (c : w64) (τ : Rat) (γl : GName) : IProp GF := c ↪[γk.lt.pr]□ (τ, γl)

instance promoRecK_persistent (γk : KVNames) (c : w64) (τ : Rat) (γl : GName) :
    Persistent (promoRecK (GF := GF) γk c τ γl) := by
  unfold promoRecK; infer_instance

/-- (#90 pg43, S7c) **A reached real time past every registration's** (the records' `τp`, `kvInv_claimSpendRec`): the
latest of the list's reached times, `0` for none. -/
theorem realTimeLbK_maxL (γk : KVNames) (G : List (Rat × List w64)) :
    ([∗list] g ∈ G, realTimeLbK (GF := GF) γk g.1) ⊢ |==> ∃ τ : Rat, realTimeLbK γk τ ∗ ⌜∀ g ∈ G, g.1 ≤ τ⌝ := by
  induction G with
  | nil =>
    iintro -
    imod monoNatLbOwn_0 (GF := GF) γk.clk with #H0
    imodintro
    iexists 0
    isplitl []
    · unfold realTimeLbK realTimeLbG
      iexists 0
      iframe H0
      ipureintro; exact Rat.le_refl
    · ipureintro; intro g hg; simp at hg
  | cons g0 G ih =>
    iintro H
    ihave ⟨#Hg, Hr⟩ := (BigSepL.bigSepL_cons).1 $$ H
    imod ih $$ Hr with ⟨%τ, #Hτ, %hτ⟩
    imodintro
    by_cases hle : g0.1 ≤ τ
    · iexists τ
      iframe Hτ
      ipureintro
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hle
      · exact hτ g hg
    · have hlt : τ < g0.1 := Rat.not_le.1 hle
      iexists g0.1
      iframe Hg
      ipureintro
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact Rat.le_refl
      · exact Rat.le_trans (hτ g hg) (Rat.le_of_lt hlt)

/-- **What a promise `(c, X)` of lease `id` is below** (§1.3, persistent): (#90 s23) its witness (W), `promiseWitK`;
(F) a registered time's floor, validated for `c`, at the lease's TTL; (S) a refresh's token of the epoch `c` on `c`'s
lessor (by `eo`), or the grant promise with its stamp, and (#90 pg97, T-pg97a) the grant in `c`'s epoch: `id` not
live at the prefix ending with `c`'s claim entry. -/
def promiseOkK (γk : KVNames) (id c : w64) (X : Rat) : IProp GF :=
  iprop(promiseWitK γk id c ∗ (∃ (τ : Rat) (t : w64), stampOkK γk c τ ∗ ttlK γk id t ∗
      ⌜X ≤ τ + ((γk.lt.D + sint.Z t * 1000000000 : Int) : Rat) / (1 + Clock.rho)⌝) ∗
    ((∃ (γl : GName) (n : Nat) (x : lease.XEntry), uint.nat c ↪[γk.lt.eo]□ (some γl : Option GName) ∗
        lease.renewTok γl id (uint.nat c) n x ∗ ⌜X ≤ x.E⌝) ∨
      (∃ (τ0 : Rat) (t : w64), id ↪[γk.lt.gs]□ τ0 ∗ ttlK γk id t ∗ ⌜X = promiseUntilK τ0 t⌝ ∗
        □ (∀ Pc : List EntryModel, monoListLbOwn γk.rlog Pc -∗
          ⌜Pc.length < 2 ^ 64 → lastIsClaim γk Pc (uint.nat c) → id ∉ (kvLeases γk Pc).ids⌝))))

instance promiseOkK_persistent (γk : KVNames) (id c : w64) (X : Rat) :
    Persistent (promiseOkK (GF := GF) γk id c X) := by
  unfold promiseOkK; infer_instance

/-- **What a close `(c, τn)` of lease `id` guarantees** (persistent): every promise under a claim `≤ c` is at most
`τn`, outside the promises' invariant (r28-srv (1): checked when a promise is appended after the close). -/
def closeOkK (γk : KVNames) (id c : w64) (τn : Rat) : IProp GF :=
  iprop(□ ∀ (c' : w64) (X : Rat), ⌜uint.Z c' ≤ uint.Z c⌝ -∗ promiseOkK γk id c' X -∗
    |={(⊤ : CoPset) \ ↑promiseN}=> ⌜X ≤ τn⌝)

instance closeOkK_persistent (γk : KVNames) (id c : w64) (τn : Rat) :
    Persistent (closeOkK (GF := GF) γk id c τn) := by
  unfold closeOkK; infer_instance

/-- **An event's justification**: a promise's `promiseOkK`; a close's reached time and guarantee. -/
def pevOkK (γk : KVNames) (id : w64) (p : PEv) : IProp GF :=
  match p.1 with
  | true => iprop(realTimeLbK γk p.2.2 ∗ closeOkK γk id p.2.1 p.2.2)
  | false => promiseOkK γk id p.2.1 p.2.2

instance pevOkK_persistent (γk : KVNames) (id : w64) (p : PEv) : Persistent (pevOkK (GF := GF) γk id p) := by
  unfold pevOkK; split <;> infer_instance

/-- **The promises' invariant** (§1.3, O2): `γk.lp`'s authority, and per lease id its event list, each event
justified, with no promise above a close it is under. -/
def promiseInvK (γk : KVNames) : IProp GF :=
  iprop(∃ Lm : GMap w64 GName, ghostMapAuth γk.lp 1 Lm ∗
    [∗map] id ↦ γp ∈ Lm, id ↪[γk.lp]□ γp ∗ ∃ ps : List PEv, monoListAuthOwn γp 1 ps ∗ ⌜pevOk ps⌝ ∗
      [∗list] q ∈ ps, pevOkK γk id q)

/-! ### The epoch owners (S6, `notes/lease-promise-ghost-s6.md` §1) -/

/-- **The claim an entry `m` makes after the prefix `P`**: if `m` moves the claim (`claimStep`) and decodes to a
request naming a member (`leasePrimary = some mid`), the claim number, the member and the entry's index. -/
def claimEntry (γk : KVNames) (P : List EntryModel) (m : EntryModel) : List (Nat × w64 × w64) :=
  if kvClaim γk (P ++ [m]) ≠ kvClaim γk P then
    match apply.irrDecode m.data with
    | some rq =>
      match rq.leasePrimary with
      | some mid => [(uint.nat (kvClaim γk (P ++ [m])), mid, m.index)]
      | none => []
    | none => []
  else []

/-- The claims of the entries `L` after the prefix `P` (`claimEntry` of each). -/
def claimsOfFrom (γk : KVNames) : List EntryModel → List EntryModel → List (Nat × w64 × w64)
  | _, [] => []
  | P, m :: L => claimEntry γk P m ++ claimsOfFrom γk (P ++ [m]) L

/-- **The claims of the committed log `L`**: for each entry that makes a claim, the claim number, the member it names
and the entry's index. -/
def claimsOf (γk : KVNames) (L : List EntryModel) : List (Nat × w64 × w64) := claimsOfFrom γk [] L

/-- Induction on a log from its end. -/
theorem claims_snoc_ind {P : List EntryModel → Prop} (nil : P []) (snoc : ∀ L m, P L → P (L ++ [m])) :
    ∀ L, P L := by
  intro L
  rw [← List.reverse_reverse L]
  induction L.reverse with
  | nil => exact nil
  | cons m R ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem claimsOfFrom_snoc (γk : KVNames) (P A : List EntryModel) (m : EntryModel) :
    claimsOfFrom γk P (A ++ [m]) = claimsOfFrom γk P A ++ claimEntry γk (P ++ A) m := by
  induction A generalizing P with
  | nil => simp [claimsOfFrom]
  | cons a A ih =>
    simp only [List.cons_append, claimsOfFrom, ih, List.append_assoc, List.nil_append]

theorem claimsOf_snoc (γk : KVNames) (L : List EntryModel) (m : EntryModel) :
    claimsOf γk (L ++ [m]) = claimsOf γk L ++ claimEntry γk L m := by
  unfold claimsOf; rw [claimsOfFrom_snoc]; rfl

theorem claimsOf_nil (γk : KVNames) : claimsOf γk [] = [] := rfl

theorem claimsOfFrom_append (γk : KVNames) (Q A B : List EntryModel) :
    claimsOfFrom γk Q (A ++ B) = claimsOfFrom γk Q A ++ claimsOfFrom γk (Q ++ A) B := by
  induction A generalizing Q with
  | nil => simp [claimsOfFrom]
  | cons a A ih =>
    simp only [List.cons_append, claimsOfFrom, ih, List.append_assoc, List.singleton_append, List.nil_append]

/-- (S6) A prefix's claims are a prefix of the log's (what the spend reads off a lower bound of the log). -/
theorem claimsOf_prefix (γk : KVNames) {P L : List EntryModel} (h : P <+: L) :
    claimsOf γk P <+: claimsOf γk L := by
  obtain ⟨R, rfl⟩ := h
  unfold claimsOf
  rw [claimsOfFrom_append]
  exact List.prefix_append _ _

/-- The claims depend on the names only through the start's consistent index. -/
theorem claimsOf_congr {γk γk' : KVNames} (h : γk.c0 = γk'.c0) : claimsOf γk = claimsOf γk' := by
  have hk : ∀ P, kvClaim γk P = kvClaim γk' P := fun P => by unfold kvClaim; rw [h]
  have he : ∀ P m, claimEntry γk P m = claimEntry γk' P m := fun P m => by unfold claimEntry; simp only [hk]
  funext L
  unfold claimsOf
  generalize ([] : List EntryModel) = P
  induction L generalizing P with
  | nil => rfl
  | cons m L ih => simp only [claimsOfFrom, he, ih]

/-- A claim entry's number is the claim after it. -/
theorem mem_claimEntry {γk : KVNames} {P : List EntryModel} {m : EntryModel} {x : Nat × w64 × w64}
    (h : x ∈ claimEntry γk P m) :
    x.1 = uint.nat (kvClaim γk (P ++ [m])) ∧ kvClaim γk (P ++ [m]) ≠ kvClaim γk P ∧
      x.2.2 = m.index ∧ ∃ rq, apply.irrDecode m.data = some rq ∧ rq.leasePrimary = some x.2.1 := by
  unfold claimEntry at h
  split at h
  · rename_i hne
    split at h
    · rename_i rq hd
      split at h
      · rename_i mid hm
        simp only [List.mem_singleton] at h
        subst h
        exact ⟨rfl, hne, rfl, rq, hd, hm⟩
      · simp at h
    · simp at h
  · simp at h

/-- An entry that moves the claim moves it by one (no wrap). -/
theorem kvClaim_snoc_moved (γk : KVNames) (L : List EntryModel) (m : EntryModel) (hL : L.length + 1 < 2 ^ 63)
    (hne : kvClaim γk (L ++ [m]) ≠ kvClaim γk L) :
    uint.nat (kvClaim γk (L ++ [m])) = uint.nat (kvClaim γk L) + 1 ∧ uint.nat (kvClaim γk L) ≤ L.length := by
  have hle := kvClaim_le_length γk L (by omega)
  rw [kvClaim_snoc] at hne ⊢
  rcases claimStep_cases γk.c0 (kvClaim γk L) m with hs | hs
  · rw [hs] at hne; exact absurd rfl hne
  · rw [hs]; constructor <;> word

/-- **Every claim of `L` is in `1 … kvClaim γk L`** (no wrap: `L` shorter than `2^63`). -/
theorem claimsOf_bounds (γk : KVNames) (L : List EntryModel) (hL : L.length < 2 ^ 63) :
    ∀ x ∈ claimsOf γk L, 1 ≤ x.1 ∧ x.1 ≤ uint.nat (kvClaim γk L) := by
  induction L using claims_snoc_ind with
  | nil => intro x hx; simp [claimsOf_nil] at hx
  | snoc L m ih =>
    simp only [List.length_append, List.length_singleton] at hL
    intro x hx
    rw [claimsOf_snoc, List.mem_append] at hx
    have hmono : uint.nat (kvClaim γk L) ≤ uint.nat (kvClaim γk (L ++ [m])) := by
      by_cases hne : kvClaim γk (L ++ [m]) = kvClaim γk L
      · rw [hne]; exact Nat.le_refl _
      · have := kvClaim_snoc_moved γk L m (by omega) hne; omega
    rcases hx with hx | hx
    · have := ih (by omega) x hx; omega
    · obtain ⟨h1, hne, -⟩ := mem_claimEntry hx
      have := kvClaim_snoc_moved γk L m (by omega) hne
      omega

/-- The new claim of an entry is above every claim of the prefix. -/
theorem claimEntry_fresh (γk : KVNames) (L : List EntryModel) (m : EntryModel) (hL : L.length + 1 < 2 ^ 63)
    (x : Nat × w64 × w64) (hx : x ∈ claimEntry γk L m) : ∀ y ∈ claimsOf γk L, y.1 < x.1 := by
  intro y hy
  have hb := claimsOf_bounds γk L (by omega) y hy
  obtain ⟨h1, hne, -⟩ := mem_claimEntry hx
  have := kvClaim_snoc_moved γk L m hL hne
  omega

/-- **The claim numbers of `L` are distinct** (they strictly grow). -/
theorem claimsOf_nodup (γk : KVNames) (L : List EntryModel) (hL : L.length < 2 ^ 63) :
    ((claimsOf γk L).map (·.1)).Nodup := by
  induction L using claims_snoc_ind with
  | nil => simp [claimsOf_nil]
  | snoc L m ih =>
    simp only [List.length_append, List.length_singleton] at hL
    rw [claimsOf_snoc, List.map_append, List.nodup_append]
    refine ⟨ih (by omega), ?_, ?_⟩
    · unfold claimEntry
      split
      · split
        · split <;> simp
        · simp
      · simp
    · intro a ha b hb
      simp only [List.mem_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      have := claimEntry_fresh γk L m (by omega) y hy x hx
      omega

/-- **The promote token of claim `c`** (§1.3 [H2]): the owned `none` entry of `eo`. -/
def promoTok (γk : KVNames) (c : Nat) : IProp GF := c ↪[γk.lt.eo] (none : Option GName)

/-- **A spent claim's record**: the claim `c` of member `mid` was spent by `mid`'s registered apply thread, whose
claim floor is at least `c`. -/
def eoSpent (γk : KVNames) (c : Nat) (mid : w64) : IProp GF :=
  iprop(∃ γa : GName, mid ↪[γk.lt.sp]□ (some γa : Option GName) ∗ monoNatLbOwn γa c)

instance eoSpent_persistent (γk : KVNames) (c : Nat) (mid : w64) : Persistent (eoSpent (GF := GF) γk c mid) := by
  unfold eoSpent; infer_instance

/-- **A claim's slot in the epoch owners' invariant**: unspent (its promote token) or spent (its owner, persistent,
with the spend's record). -/
def eoSlot (γk : KVNames) (x : Nat × w64 × w64) : IProp GF :=
  iprop(promoTok γk x.1 ∨ ∃ γl : GName, x.1 ↪[γk.lt.eo]□ (some γl : Option GName) ∗ eoSpent γk x.1 x.2.1)

/-- (S6) **The epoch owners' invariant**, a conjunct of `kvMainN`'s body at the committed log `L`: in a revocable
deployment the authority of `eo` over exactly the claims of `L`, each unspent or spent (`eoSlot`), and the spenders'
authority; in any other, `True` (a revocable deployment never restarts, so uniqueness in one boot is all it needs). -/
def eoInvK (γk : KVNames) (L : List EntryModel) : IProp GF :=
  if γk.lm = .revocable then
    iprop(∃ (O : GMap Nat (Option GName)) (S : GMap w64 (Option GName)),
      ghostMapAuth γk.lt.eo 1 O ∗ ghostMapAuth γk.lt.sp 1 S ∗
      ⌜∀ c, O.lookup c ≠ none ↔ c ∈ (claimsOf γk L).map (·.1)⌝ ∗
      [∗list] x ∈ claimsOf γk L, eoSlot γk x)
  else iprop(True)

instance eoSpent_timeless (γk : KVNames) (c : Nat) (mid : w64) : Timeless (eoSpent (GF := GF) γk c mid) := by
  unfold eoSpent; infer_instance

instance promoTok_timeless (γk : KVNames) (c : Nat) : Timeless (promoTok (GF := GF) γk c) := by
  unfold promoTok; infer_instance

instance eoSlot_timeless (γk : KVNames) (x : Nat × w64 × w64) : Timeless (eoSlot (GF := GF) γk x) := by
  unfold eoSlot; infer_instance

instance eoInvK_timeless (γk : KVNames) (L : List EntryModel) : Timeless (eoInvK (GF := GF) γk L) := by
  unfold eoInvK; split <;> infer_instance

/-- **The registration right of member `mid`** (exclusive): `none` at `sp`. -/
def spRight (γk : KVNames) (mid : w64) : IProp GF := mid ↪[γk.lt.sp] (none : Option GName)

/-- (S6) **The apply thread's spender row**: registered as `mid`'s spender with floor name `γa`, the floor's authority
at `f` (the latest claim it spent or passed). -/
def spRow (γk : KVNames) (mid : w64) (γa : GName) (f : Nat) : IProp GF :=
  iprop(mid ↪[γk.lt.sp]□ (some γa : Option GName) ∗ monoNatAuthOwn γa 1 f)

/-- (S5c of the promise ghost, ledger 2026-12-10 pg19) **The spend of the claim `c` of member `mid`**: `mid`'s
spender row below `c` becomes the row at `c` and `c`'s promote record, owned by any lessor name `γl` (what
`kvInv_spend` gives at a committed prefix holding the claim). Persistent. (#90 pg43, ledger "2026-12-11 pg41 (S7c)"
on the record, ruling 2 of coordinator-E #84 7602833783) With the claim's promotion record, made in the same step
(`kvInv_claimSpendRec`): its reached real time `τp` and the clock mirror, from which `leasePromote` makes
`lease.reachedBy τp` (`reachedBy_of_lbK`). Unguarded: spends happen only in a revocable deployment (`srvLPEv`'s
revocable arm), where the KV invariant has the mirror. -/
def claimSpend (γk : KVNames) (mid : w64) (c : Nat) : IProp GF :=
  iprop(□ ∀ (γa γl : GName) (f : Nat), ⌜f < c⌝ -∗ spRow γk mid γa f ={⊤}=∗
    spRow γk mid γa c ∗ c ↪[γk.lt.eo]□ (some γl : Option GName) ∗
    ∃ (k : w64) (τp : Rat), ⌜uint.nat k = c⌝ ∗ promoRecK γk k τp γl ∗ realTimeLbK γk τp ∗
      leasetiming.clockTieX γk)

instance claimSpend_persistent (γk : KVNames) (mid : w64) (c : Nat) :
    Persistent (claimSpend (GF := GF) γk mid c) := by
  unfold claimSpend; infer_instance

/-- (S6) **The spender's registration** at the epoch owners' invariant (`notes/lease-promise-ghost-s6.md` §1.3): in a
revocable deployment, member `mid`'s right (`none` at `sp`) becomes a spender row at floor `0`, at a fresh floor name
`γa` (the entry updated to `some γa` and persisted); the invariant keeps its claims. -/
theorem eoInvK_register (γk : KVNames) (L : List EntryModel) (mid : w64) (hlm : γk.lm = .revocable) :
    eoInvK (GF := GF) γk L ∗ spRight γk mid ⊢ |==> ∃ γa : GName, eoInvK γk L ∗ spRow γk mid γa 0 := by
  unfold eoInvK spRight spRow
  rw [if_pos hlm]
  iintro ⟨⟨%O, %S, HO, HS, %Hdom, Hl⟩, Hr⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%γa, Ha, -⟩
  imod (ghost_map_update (GF := GF) (some γa : Option GName)) $$ HS Hr with ⟨HS, Hr⟩
  imod (ghostMapElem_persist (GF := GF) mid γk.lt.sp _ (some γa : Option GName)) $$ Hr with #Hr
  imodintro
  iexists γa
  isplitl [HO HS Hl]
  · iexists O, (S.insert mid (some γa))
    iframe HO HS Hl
    ipureintro; exact Hdom
  iframe Ha Hr

/-- (S6) **The spend** (`notes/lease-promise-ghost-s6.md` §1.3): in a revocable deployment, a claim `c` of member `mid`
in the log's claims, and `mid`'s spender row below `c`: the claim's slot is unspent (a spent one's record would put the
row's floor at least at `c`), its promote token becomes `γl`'s (persistent), the row's floor rises to `c`, and the slot
records the spend. -/
theorem eoInvK_spend (γk : KVNames) (L : List EntryModel) (c : Nat) (mid j : w64) (γa γl : GName) (f : Nat)
    (hlm : γk.lm = .revocable) (hx : (c, mid, j) ∈ claimsOf γk L) (hf : f < c) :
    eoInvK (GF := GF) γk L ∗ spRow γk mid γa f ⊢
      |==> (eoInvK γk L ∗ spRow γk mid γa c ∗ c ↪[γk.lt.eo]□ (some γl : Option GName)) := by
  unfold eoInvK spRow
  rw [if_pos hlm]
  iintro ⟨⟨%O, %S, HO, HS, %Hdom, Hl⟩, #Hsp, Ha⟩
  icases BigSepL.bigSepL_mem_acc hx $$ Hl with ⟨Hx, Hl⟩
  iunfold eoSlot at Hx
  icases Hx with (Ht | ⟨%γl', #He, #Hs⟩)
  · iunfold promoTok at Ht
    imod (ghost_map_update (GF := GF) (some γl : Option GName)) $$ HO Ht with ⟨HO, Ht⟩
    imod (ghostMapElem_persist (GF := GF) _ γk.lt.eo _ (some γl : Option GName)) $$ Ht with #Ht
    imod (mono_nat_own_update (GF := GF) c (Nat.le_of_lt hf)) $$ Ha with ⟨Ha, #Hlb⟩
    imodintro
    isplitl [HO HS Hl]
    · iexists (O.insert c (some γl)), S
      iframe HO HS
      isplitr
      · ipureintro
        intro c'
        rw [← Hdom c']
        show (O.insert c (some γl)) !! c' ≠ none ↔ _
        rw [GMap.lookup_insert_eq_iff]
        by_cases hc : c = c'
        · subst hc
          rw [if_pos rfl]
          constructor
          · intro _
            show O !! c ≠ none
            exact (Hdom c).2 (List.mem_map.2 ⟨(c, mid, j), hx, rfl⟩)
          · intro _; exact Option.some_ne_none _
        · simp only [hc, if_false]
      · iapply Hl
        iunfold eoSlot
        iright
        iexists γl
        isplitl []
        · iexact Ht
        · iunfold eoSpent
          iexists γa
          isplitl []
          · iexact Hsp
          · iexact Hlb
    · isplitl [Ha]
      · isplitl []
        · iexact Hsp
        · iexact Ha
      · iexact Ht
  · iunfold eoSpent at Hs
    icases Hs with ⟨%γa', #Hsp', #Hlb'⟩
    ihave %Heq := ghostMapElem_agree (GF := GF) _ γk.lt.sp _ _ _ _ $$ Hsp Hsp'
    obtain rfl := Option.some.inj Heq
    ihave %Hv := monoNatLbOwn_valid (GF := GF) γa 1 f c $$ Ha Hlb'
    exfalso
    exact absurd Hv.2 (by omega)

/-- (#90 pg43, S7c) **A claim the row below it can still spend has no owner yet**: in a revocable deployment, with
`mid`'s spender row below the claim `c` of `mid` in the log's claims, no `c ↪[eo]□ some γl` exists (an unspent slot owns
the `none` entry; a spent one's record would put the row's floor at least at `c`). What `kvInv_claimSpendRec` uses to
find the promotion records free at the claim. -/
theorem eoInvK_unspent (γk : KVNames) (L : List EntryModel) (c : Nat) (mid j : w64) (γa γl : GName) (f : Nat)
    (hlm : γk.lm = .revocable) (hx : (c, mid, j) ∈ claimsOf γk L) (hf : f < c) :
    eoInvK (GF := GF) γk L ∗ spRow γk mid γa f ∗ c ↪[γk.lt.eo]□ (some γl : Option GName) ⊢ False := by
  unfold eoInvK spRow
  rw [if_pos hlm]
  iintro ⟨⟨%O, %S, HO, HS, %Hdom, Hl⟩, ⟨#Hsp, Ha⟩, #He⟩
  icases BigSepL.bigSepL_mem_acc hx $$ Hl with ⟨Hx, -⟩
  iunfold eoSlot at Hx
  icases Hx with (Ht | ⟨%γl', #He', #Hs⟩)
  · iunfold promoTok at Ht
    ihave %Heq := ghostMapElem_agree (GF := GF) _ γk.lt.eo _ _ _ _ $$ Ht He
    cases Heq
  · iunfold eoSpent at Hs
    icases Hs with ⟨%γa', #Hsp', #Hlb'⟩
    ihave %Heq := ghostMapElem_agree (GF := GF) _ γk.lt.sp _ _ _ _ $$ Hsp Hsp'
    obtain rfl := Option.some.inj Heq
    ihave %Hv := monoNatLbOwn_valid (GF := GF) γa 1 f c $$ Ha Hlb'
    exfalso
    exact absurd Hv.2 (by omega)

/-- An entry makes at most one claim. -/
theorem claimEntry_cases (γk : KVNames) (L : List EntryModel) (m : EntryModel) :
    claimEntry γk L m = [] ∨ ∃ x, claimEntry γk L m = [x] := by
  unfold claimEntry
  split
  · split
    · split
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- **The commit of an entry**: a claim entry mints its claim's promote token (fresh: the claim numbers grow), any
other leaves the epoch owners' invariant as it was. -/
theorem eoInvK_snoc (γk : KVNames) (L : List EntryModel) (m : EntryModel) (hL : L.length + 1 < 2 ^ 63) :
    eoInvK (GF := GF) γk L ⊢ |==> eoInvK γk (L ++ [m]) := by
  unfold eoInvK
  split
  · iintro ⟨%O, %S, HO, HS, %Hdom, Hl⟩
    rw [claimsOf_snoc]
    rcases claimEntry_cases γk L m with he | ⟨x, he⟩
    · rw [he, List.append_nil]
      imodintro
      iexists O, S
      iframe HO HS Hl
      ipureintro; exact Hdom
    · rw [he]
      have hfr : O.lookup x.1 = none := by
        cases hO : O.lookup x.1 with
        | none => rfl
        | some v =>
          exfalso
          obtain ⟨y, hy, hyx⟩ := List.mem_map.1 ((Hdom x.1).1 (by rw [hO]; simp))
          have := claimEntry_fresh γk L m hL x (by rw [he]; exact List.mem_singleton_self x) y hy
          omega
      imod (ghost_map_insert (GF := GF) x.1 (none : Option GName) hfr) $$ HO with ⟨HO, Ht⟩
      imodintro
      iexists (O.insert x.1 none), S
      iframe HO HS
      isplitr
      · ipureintro
        intro c
        rw [List.map_append, List.mem_append, ← Hdom c]
        show (O.insert x.1 none) !! c ≠ none ↔ _
        rw [GMap.lookup_insert_eq_iff]
        by_cases hc : x.1 = c
        · subst hc; simp
        · simp only [hc, if_false, List.map_cons, List.map_nil, List.mem_singleton]
          constructor
          · intro h; exact Or.inl h
          · rintro (h | h)
            · exact h
            · exact absurd h.symm hc
      · iapply BigSepL.bigSepL_snoc.2
        iframe Hl
        iunfold eoSlot
        ileft
        iunfold promoTok; iexact Ht
  · iintro H; imodintro; iexact H

/-- `eoInvK_snoc` at the KV invariant's size fact. -/
theorem eoInvK_snocK (γk : KVNames) (L : List EntryModel) (m : EntryModel) (h : kvLogSmall γk L) :
    eoInvK (GF := GF) γk L ⊢ |==> eoInvK γk (L ++ [m]) :=
  eoInvK_snoc γk L m (by have := h.2; omega)

/-- **The epoch owners' invariant at a log of no claim** (the bootstrap log's conf changes), from the authorities
of `eo` (empty) and of `sp` (the members' rights, `S`). -/
theorem eoInvK_init (γk : KVNames) (L : List EntryModel) (S : GMap w64 (Option GName))
    (hL : claimsOf γk L = []) :
    ⊢ ghostMapAuth (GF := GF) γk.lt.eo 1 (∅ : GMap Nat (Option GName)) -∗ ghostMapAuth γk.lt.sp 1 S -∗
      eoInvK γk L := by
  iintro HO HS
  unfold eoInvK
  split
  · iexists ∅, S
    iframe HO HS
    rw [hL]
    isplitr
    · ipureintro; intro c; simp
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  · itrivial

/-- A log of no normal entry makes no claim. -/
theorem claimsOf_noNormal (γk : KVNames) (L : List EntryModel) (h : ∀ m ∈ L, m.typ ≠ W32 0) :
    claimsOf γk L = [] := by
  induction L using claims_snoc_ind with
  | nil => rfl
  | snoc L m ih =>
    rw [claimsOf_snoc, ih (fun e he => h e (List.mem_append_left _ he)), List.nil_append]
    have hm := h m (List.mem_append_right _ (List.mem_singleton_self m))
    unfold claimEntry
    rw [if_neg]
    intro hne
    apply hne
    rw [kvClaim_snoc]
    unfold claimStep
    rw [if_neg]
    rintro ⟨h0, -⟩
    exact hm h0

/-- **The members' registration rights, minted** (#90 pg11, S6-b option (1)): from the spenders' authority at `S`, with
no member of `ps` in it, one right `spRight γk id` per member, each minted once (`ps` without duplicates). -/
theorem spRights_alloc (γk : KVNames) (ps : List w64) :
    ∀ (S : GMap w64 (Option GName)), ps.Nodup → (∀ id ∈ ps, S.lookup id = none) →
    ⊢ ghostMapAuth (GF := GF) γk.lt.sp 1 S ==∗ ∃ S' : GMap w64 (Option GName),
        ghostMapAuth γk.lt.sp 1 S' ∗ [∗list] id ∈ ps, spRight γk id := by
  induction ps with
  | nil =>
    intro S _ _
    iintro H
    imodintro
    iexists S
    iframe H
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  | cons q ps ih =>
    intro S hnd hS
    iintro H
    imod (ghost_map_insert (GF := GF) (γ := γk.lt.sp) q (none : Option GName) (hS q (List.mem_cons_self ..))) $$ H
      with ⟨H, Hq⟩
    have hnd' := List.nodup_cons.1 hnd
    imod (ih (S.insert q none) hnd'.2 (fun id h => by
        have hne : q ≠ id := fun e => hnd'.1 (e ▸ h)
        show (S.insert q none) !! id = none
        rw [GMap.lookup_insert_ne _ _ hne]
        exact hS id (List.mem_cons_of_mem _ h))) $$ H with ⟨%S', H, Hs⟩
    imodintro
    iexists S'
    iframe H
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hq]
    · iunfold spRight; iexact Hq
    · iexact Hs

/-- (#90 keepAliveOnce N, coordinator-E #84 7641444073) **The log's revoked grant ids**: its revocable grant ids not
live in the table of `L` (what `gsInvK`'s admission asks evidence of). -/
def logRevokedIds (γk : KVNames) (L : List EntryModel) : List w64 :=
  (logRevGrantIds γk.lm L).filter (fun id => decide (id ∉ (kvLeases γk L).ids))

omit [GoLocalContext] in
/-- (#90 keepAliveOnce N) **An id the entry `m` adds to the revoked ids** is not live after it, and either `m` grants
it (a grant the KV refused) or it was live before (the entry removed it). -/
theorem logRevokedIds_new (γk : KVNames) (L : List EntryModel) (m : EntryModel) (id : w64)
    (h1 : id ∈ logRevokedIds γk (L ++ [m])) (h2 : id ∉ logRevokedIds γk L) :
    id ∉ (kvLeases γk (L ++ [m])).ids ∧
      (entryRevGrantId γk.lm m = some id ∨ id ∈ (kvLeases γk L).ids) := by
  unfold logRevokedIds at h1 h2
  rw [List.mem_filter, logRevGrantIds_snoc] at h1
  obtain ⟨hg, hout⟩ := h1
  have hout' : id ∉ (kvLeases γk (L ++ [m])).ids := by simpa using hout
  refine ⟨hout', ?_⟩
  rcases List.mem_append.1 hg with hg | hg
  · right
    refine Classical.byContradiction fun hn => h2 (List.mem_filter.2 ⟨hg, ?_⟩)
    simpa using hn
  · left
    cases he : entryRevGrantId γk.lm m with
    | none => rw [he] at hg; simp at hg
    | some x =>
      rw [he] at hg
      simp only [Option.toList_some, List.mem_singleton] at hg
      rw [hg]

/-- (#90 keepAliveOnce N) **The evidence for the ids an entry adds to the revoked ids** (`gsInvK`'s admission, its
commit step's premise): auth on, or the id revoked with its evidence (`revokedK`). Boxed: persistent. -/
def newRevokedOk (γk : KVNames) (L : List EntryModel) (m : EntryModel) : IProp GF :=
  iprop(□ ∀ id : w64, ⌜id ∈ logRevokedIds γk (L ++ [m]) ∧ id ∉ logRevokedIds γk L⌝ -∗
    ⌜γk.au = true⌝ ∨ revokedK γk id)

instance newRevokedOk_persistent (γk : KVNames) (L : List EntryModel) (m : EntryModel) :
    Persistent (newRevokedOk (GF := GF) γk L m) := by
  unfold newRevokedOk; infer_instance

/-- (#90 keepAliveOnce N) Auth on: the admission's left side. -/
theorem newRevokedOk_au (γk : KVNames) (L : List EntryModel) (m : EntryModel) (h : γk.au = true) :
    ⊢ newRevokedOk (GF := GF) γk L m := by
  unfold newRevokedOk
  imodintro
  iintro %id %_
  ileft
  ipureintro
  exact h

/-- (#90 keepAliveOnce N) **An entry that revokes nothing**: its revocable grant (if any) is live after it, and it
removes no lease; it adds no revoked id. -/
theorem newRevokedOk_of (γk : KVNames) (L : List EntryModel) (m : EntryModel)
    (hg : ∀ id, entryRevGrantId γk.lm m = some id → id ∈ (kvLeases γk (L ++ [m])).ids)
    (hl : ∀ id, id ∈ (kvLeases γk L).ids → id ∈ (kvLeases γk (L ++ [m])).ids) :
    ⊢ newRevokedOk (GF := GF) γk L m := by
  unfold newRevokedOk
  imodintro
  iintro %id %hid
  obtain ⟨hout, h | h⟩ := logRevokedIds_new γk L m id hid.1 hid.2
  · exact absurd (hg id h) hout
  · exact absurd (hl id h) hout

/-- (#90 keepAliveOnce N) An entry of no revocable grant that keeps the lease table adds no revoked id. -/
theorem newRevokedOk_same (γk : KVNames) (L : List EntryModel) (m : EntryModel)
    (hg : entryRevGrantId γk.lm m = none) (hl : kvLeases γk (L ++ [m]) = kvLeases γk L) :
    ⊢ newRevokedOk (GF := GF) γk L m :=
  newRevokedOk_of γk L m (fun id h => absurd (hg ▸ h) (by simp)) (fun id h => hl ▸ h)

/-- (#90 keepAliveOnce N) An entry that adds at most the revoked id `x`, given `x`'s evidence. -/
theorem newRevokedOk_one (γk : KVNames) (L : List EntryModel) (m : EntryModel) (x : w64)
    (h : ∀ id, id ∈ logRevokedIds γk (L ++ [m]) → id ∉ logRevokedIds γk L → id = x) :
    revokedK (GF := GF) γk x ⊢ newRevokedOk γk L m := by
  unfold newRevokedOk
  iintro #Hr
  imodintro
  iintro %id %hid
  obtain rfl := h id hid.1 hid.2
  iright
  iexact Hr

/-- (#90 keepAliveOnce N) **The admission carried over an entry**: the old ids' evidence, and the new ones'
(`newRevokedOk`). -/
theorem revokedIds_snoc (γk : KVNames) (L : List EntryModel) (m : EntryModel) :
    ⊢ ([∗list] id ∈ logRevokedIds γk L, ⌜γk.au = true⌝ ∨ revokedK (GF := GF) γk id) -∗ newRevokedOk γk L m -∗
      [∗list] id ∈ logRevokedIds γk (L ++ [m]), ⌜γk.au = true⌝ ∨ revokedK γk id := by
  iintro #Hold #Hn
  have h : ∀ (k : Nat) (x : w64), (logRevokedIds γk (L ++ [m]))[k]? = some x →
      iprop(□ (([∗list] id ∈ logRevokedIds γk L, ⌜γk.au = true⌝ ∨ revokedK (GF := GF) γk id) ∗
        newRevokedOk γk L m)) ⊢ iprop(⌜γk.au = true⌝ ∨ revokedK γk x) := by
    intro k x hk
    unfold newRevokedOk
    iintro #H
    icases H with ⟨#Hold, #Hn⟩
    have hx : x ∈ logRevokedIds γk (L ++ [m]) := List.mem_iff_getElem?.2 ⟨k, hk⟩
    by_cases hin : x ∈ logRevokedIds γk L
    · iapply (BigSepL.bigSepL_mem (PROP := IProp GF) hin) $$ Hold
    · iapply Hn
      ipureintro
      exact ⟨hx, hin⟩
  iapply (BigSepL.bigSepL_intro (PROP := IProp GF)
    (Φ := fun _ id => iprop(⌜γk.au = true⌝ ∨ revokedK (GF := GF) γk id)) h)
  imodintro
  isplitl []
  · iexact Hold
  · iexact Hn

/-- (#90 pg53, S8c; ledger pg53, coordinator-E #84 7606540027; design `notes/lease-promise-ghost-s78.md` §2.4) **The
grant stamps' invariant**, a conjunct of `kvMainN`'s body beside `eoInvK`, at the committed log `L`: in a revocable
deployment the authorities of the grant stamps (`gs`, `id ↦ τ0`) and of the grant-once tokens' names (`go`, `id ↦ γt`)
over exactly the log's revocable grant ids, and each such id's stamp (persistent); `True` otherwise. (#90 pg89, ledger
pg88 T1, coordinator-E #84 7617283391) Each stamp with real time past it (`realTimeLbK`, the commit's bound). (#90 D3,
coordinator-E #84 7637848599) The revoke rights' authority (`rt`, `id ↦ ()`, `revokeTokK`) over the same ids: each
grant's commit mints its id's right, owned whole, so a consumed right stays consumed. (#90 keepAliveOnce N,
coordinator-E #84 7641444073) The admission: each revoked grant id of the log (`logRevokedIds`) revoked with its
evidence (`revokedK`), or auth on. -/
def gsInvK (γk : KVNames) (L : List EntryModel) : IProp GF :=
  if γk.lm = .revocable then
    iprop(∃ (G : GMap w64 Rat) (O : GMap w64 GName), ghostMapAuth γk.lt.gs 1 G ∗ ghostMapAuth γk.lt.go 1 O ∗
      ⌜∀ id, G.lookup id ≠ none ↔ id ∈ logRevGrantIds γk.lm L⌝ ∗
      ⌜∀ id, O.lookup id ≠ none ↔ id ∈ logRevGrantIds γk.lm L⌝ ∗
      (∃ R : GMap w64 Unit, ghostMapAuth γk.rt 1 R ∗ ⌜∀ id, R.lookup id ≠ none ↔ id ∈ logRevGrantIds γk.lm L⌝) ∗
      ([∗list] id ∈ logRevGrantIds γk.lm L, ∃ τ0 : Rat, id ↪[γk.lt.gs]□ τ0 ∗ realTimeLbK γk τ0) ∗
      [∗list] id ∈ logRevokedIds γk L, ⌜γk.au = true⌝ ∨ revokedK γk id)
  else iprop(True)

instance gsInvK_timeless (γk : KVNames) (L : List EntryModel) : Timeless (gsInvK (GF := GF) γk L) := by
  haveI hR : ∀ id : w64, Timeless (PROP := IProp GF) iprop(revokedK (GF := GF) γk id) := fun id =>
    revokedK_timeless γk id
  haveI hO : ∀ id : w64, Timeless (PROP := IProp GF) iprop(⌜γk.au = true⌝ ∨ revokedK (GF := GF) γk id) := fun id =>
    inferInstance
  haveI : Timeless (PROP := IProp GF) iprop([∗list] id ∈ logRevokedIds γk L, ⌜γk.au = true⌝ ∨ revokedK (GF := GF) γk id) :=
    BigSepL.bigSepL_timeless (fun _ => hO _)
  unfold gsInvK; split <;> infer_instance

/-- (S8c) **The grant stamps' invariant at a log of no grant**, from the authorities of `gs`, `go` and (D3) `rt`,
empty. -/
theorem gsInvK_init (γk : KVNames) (L : List EntryModel) (hL : logRevGrantIds γk.lm L = []) :
    ⊢ ghostMapAuth (GF := GF) γk.lt.gs 1 (∅ : GMap w64 Rat) -∗ ghostMapAuth γk.lt.go 1 (∅ : GMap w64 GName) -∗
      ghostMapAuth γk.rt 1 (∅ : GMap w64 Unit) -∗ gsInvK γk L := by
  iintro HG HO HR
  have hR : logRevokedIds γk L = [] := by unfold logRevokedIds; rw [hL]; rfl
  unfold gsInvK
  split
  · iexists ∅, ∅
    iframe HG HO
    rw [hL, hR]
    isplitr
    · ipureintro; intro id; simp
    isplitr
    · ipureintro; intro id; simp
    isplitl [HR]
    · iexists ∅
      iframe HR
      ipureintro; intro id; simp
    · isplitl []
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  · itrivial

/-- (S8c) **The commit of an entry**: a revocable grant of an id new to the log stamps it at `τ0` and names its
grant-once token (fresh), handed out; any other entry leaves the maps as they were (a repeated id keeps its stamp).
(#90 pg89, ledger pg88 T1) Given real time past `τ0` at a revocable grant. (#90 keepAliveOnce N) Given the
evidence of the ids the entry adds to the revoked ones (`newRevokedOk`). -/
theorem gsInvK_snoc (γk : KVNames) (L : List EntryModel) (m : EntryModel) (τ0 : Rat) :
    newRevokedOk (GF := GF) γk L m ∗
      (⌜γk.lm = .revocable ∧ entryRevGrantId γk.lm m ≠ none⌝ → realTimeLbK (GF := GF) γk τ0) ∗
      gsInvK (GF := GF) γk L ⊢ |==> (gsInvK γk (L ++ [m]) ∗
      (∀ id : w64, ⌜γk.lm = .revocable ∧ entryRevGrantId γk.lm m = some id ∧ id ∉ logRevGrantIds γk.lm L⌝ -∗
        id ↪[γk.lt.gs]□ τ0 ∗ ∃ γt : GName, id ↪[γk.lt.go]□ γt ∗ token γt ∗ revokeTokK γk id)) := by
  unfold gsInvK
  split
  · rename_i hlm
    iintro ⟨#Hn, Hτ, %G, %O, HG, HO, %HdG, %HdO, ⟨%R, HR, %HdR⟩, #Hl, #Hrv⟩
    ihave #Hrv' := revokedIds_snoc (GF := GF) γk L m $$ Hrv Hn
    rw [logRevGrantIds_snoc]
    cases he : entryRevGrantId γk.lm m with
    | none =>
      simp only [Option.toList_none, List.append_nil]
      imodintro
      isplitl [HG HO HR]
      · iexists G, O
        iframe HG HO Hl Hrv'
        isplitr
        · ipureintro; exact HdG
        isplitr
        · ipureintro; exact HdO
        iexists R
        iframe HR
        ipureintro; exact HdR
      · iintro %x %hx
        exact absurd hx.2.1 (by simp)
    | some id =>
      simp only [Option.toList_some]
      by_cases hin : id ∈ logRevGrantIds γk.lm L
      · imodintro
        isplitl [HG HO HR]
        · iexists G, O
          iframe HG HO
          have hsame : ∀ x, x ∈ logRevGrantIds γk.lm L ++ [id] ↔ x ∈ logRevGrantIds γk.lm L := by
            intro x
            rw [List.mem_append, List.mem_singleton]
            constructor
            · rintro (h | rfl)
              · exact h
              · exact hin
            · exact Or.inl
          isplitr
          · ipureintro; intro x; rw [hsame x]; exact HdG x
          isplitr
          · ipureintro; intro x; rw [hsame x]; exact HdO x
          isplitl [HR]
          · iexists R
            iframe HR
            ipureintro; intro x; rw [hsame x]; exact HdR x
          · iframe Hrv'
            iapply (BigSepL.bigSepL_snoc (PROP := IProp GF)).2
            isplitl []
            · iexact Hl
            · iapply (BigSepL.bigSepL_mem (PROP := IProp GF) hin) $$ Hl
        · iintro %x %hx
          obtain ⟨-, hx2, hx3⟩ := hx
          injection hx2 with hx2
          subst hx2
          exact absurd hin hx3
      · have hG : G.lookup id = none := by
          cases h : G.lookup id with
          | none => rfl
          | some v => exact absurd ((HdG id).1 (by rw [h]; simp)) hin
        have hO : O.lookup id = none := by
          cases h : O.lookup id with
          | none => rfl
          | some v => exact absurd ((HdO id).1 (by rw [h]; simp)) hin
        have hR : R.lookup id = none := by
          cases h : R.lookup id with
          | none => rfl
          | some v => exact absurd ((HdR id).1 (by rw [h]; simp)) hin
        have hrv' : γk.lm = .revocable ∧ some id ≠ none := ⟨hlm, by simp⟩
        ihave #Hlb := Hτ $$ %hrv'
        imod (ghost_map_insert_persist (GF := GF) (γ := γk.lt.gs) id τ0 hG) $$ HG with ⟨HG, #Hs⟩
        imod token_alloc (GF := GF) with ⟨%γt, Ht⟩
        imod (ghost_map_insert_persist (GF := GF) (γ := γk.lt.go) id γt hO) $$ HO with ⟨HO, #Ho⟩
        imod (ghost_map_insert (GF := GF) (γ := γk.rt) id () hR) $$ HR with ⟨HR, Hrt⟩
        have hdom : ∀ {V : Type} (M : GMap w64 V) (v : V),
            (∀ x, M.lookup x ≠ none ↔ x ∈ logRevGrantIds γk.lm L) →
            ∀ x, (M.insert id v).lookup x ≠ none ↔ x ∈ logRevGrantIds γk.lm L ++ [id] := by
          intro V M v hM x
          rw [List.mem_append, List.mem_singleton, ← hM x]
          show (M.insert id v) !! x ≠ none ↔ _
          rw [GMap.lookup_insert_eq_iff]
          by_cases hx : id = x
          · subst hx; simp
          · simp only [hx, if_false]
            constructor
            · intro h; exact Or.inl h
            · rintro (h | h)
              · exact h
              · exact absurd h.symm hx
        imodintro
        isplitl [HG HO HR]
        · iexists (G.insert id τ0), (O.insert id γt)
          iframe HG HO
          isplitr
          · ipureintro; exact hdom G τ0 HdG
          isplitr
          · ipureintro; exact hdom O γt HdO
          isplitl [HR]
          · iexists (R.insert id ())
            iframe HR
            ipureintro; exact hdom R () HdR
          · iframe Hrv'
            iapply (BigSepL.bigSepL_snoc (PROP := IProp GF)).2
            isplitl []
            · iexact Hl
            · iexists τ0; iframe Hs Hlb
        · iintro %x %hx
          obtain ⟨-, hx2, -⟩ := hx
          injection hx2 with hx2
          subst hx2
          iframe Hs
          iexists γt
          iframe Ho Ht
          iunfold revokeTokK
          iexact Hrt
  · iintro ⟨-, -, -⟩
    imodintro
    isplitr
    · itrivial
    · iintro %x %hx
      exact absurd hx.1 (by assumption)

/-- (S8c) The commit of an entry at the KV invariant's two ghost-only conjuncts of the log (`eoInvK_snocK`,
`gsInvK_snoc` at the stamp `0`, the token dropped: the grant's commit step on `LeaseGrant`'s path is S8c's next).
(#90 keepAliveOnce N) Given the evidence of the ids the entry adds to the revoked ones. -/
theorem eoGsInvK_snocK (γk : KVNames) (L : List EntryModel) (m : EntryModel) (h : kvLogSmall γk L) :
    ⊢ newRevokedOk (GF := GF) γk L m -∗ eoInvK γk L ∗ gsInvK γk L -∗
      |==> (eoInvK γk (L ++ [m]) ∗ gsInvK γk (L ++ [m])) := by
  iintro #Hn ⟨Heo, Hgs⟩
  imod (eoInvK_snocK (GF := GF) γk L m h) $$ Heo with Heo
  imod (realTimeLbK_zero (GF := GF) γk) with #H0
  imod (gsInvK_snoc (GF := GF) γk L m 0) $$ [H0 Hgs] with ⟨Hgs, -⟩
  · iframe Hgs Hn; iintro %_; iexact H0
  imodintro
  iframe Heo Hgs

/-- (S8c; design `notes/lease-promise-ghost-s78.md` §2.4, ledger pg53) **Real time has reached `τ0`, if given**
(persistent): `realTimeLbK` at `some τ0`, nothing at `none`. -/
def realTimeLbKO (γk : KVNames) (oτ0 : Option Nat) : IProp GF :=
  match oτ0 with
  | none => iprop(True)
  | some τ0 => realTimeLbK γk ((τ0 : Nat) : Rat)

theorem realTimeLbKO_none (γk : KVNames) : realTimeLbKO (GF := GF) γk none = iprop(True) := rfl

theorem realTimeLbKO_some (γk : KVNames) (τ0 : Nat) :
    realTimeLbKO (GF := GF) γk (some τ0) = realTimeLbK γk ((τ0 : Nat) : Rat) := rfl

/-- (#90 S8c) **Real time has reached the given time, or `0`** (`realTimeLbK_zero` at `none`). -/
theorem realTimeLbKO_getD (γk : KVNames) (oτ0 : Option Nat) :
    ⊢ realTimeLbKO (GF := GF) γk oτ0 -∗ |==> realTimeLbK γk ((oτ0.getD 0 : Nat) : Rat) := by
  cases oτ0 with
  | none =>
    rw [show (((none : Option Nat).getD 0 : Nat) : Rat) = 0 by simp]
    iintro -
    iapply realTimeLbK_zero
  | some τ0 =>
    rw [realTimeLbKO_some, show ((some τ0).getD 0 : Nat) = τ0 from rfl]
    iintro #H
    imodintro; iexact H

instance realTimeLbKO_persistent (γk : KVNames) (oτ0 : Option Nat) :
    Persistent (realTimeLbKO (GF := GF) γk oτ0) := by
  unfold realTimeLbKO; split <;> infer_instance

end srv

section srvHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The lease timing's invariants** (#90, the promise ghost's S4; `tmp/s23-plan.md` §1, clock-free): the promises'
invariant at `promiseN` and the promotion records' at `promoN`, the conjunct of the KV invariant (`kvInv`) every lease
path reads them from. Allocated with the KV invariant (`kvInvOn_alloc_boot`), at empty states. (#90 pg25, S7a;
coordinator-E #84 7597332174, R-m) And, in a revocable deployment, the clock mirror at the program's own clock
instances (`leasetiming.clockTieX`, instance-free, its instances pinned by `HasExt`): what the clock-reading lease
paths compare a reading with a K-level bound by. (#90 pg31, T1″ (A)) At the member's raft names `γs` (the
promotion records' committed prefixes, `promoInvK`). -/
def leaseTimeInvK (γk : KVNames) (γs : ServerRaftNames) : IProp GF :=
  iprop(inv promiseN (promiseInvK γk) ∗ inv promoN (promoInvK γk γs) ∗
    (⌜γk.lm = .revocable⌝ -∗ leasetiming.clockTieX γk))

instance leaseTimeInvK_persistent (γk : KVNames) (γs : ServerRaftNames) :
    Persistent (leaseTimeInvK (GF := GF) γk γs) := by
  unfold leaseTimeInvK; infer_instance

/-- **The lease timing's invariants at empty states**: from the authorities of the promises' map `γk.lp`, the
promotion records' map `γk.lt.pr` and the registrations' list `γk.lt.rg`, each empty (the starts allocate the three
names fresh, `kvInvOn_alloc_boot`'s callers); (pg25, S7a) with the start's guarded mirror at the KV names' clock. -/
theorem leaseTimeInvK_alloc (γk : KVNames) (γs : ServerRaftNames) (E : CoPset) :
    ⊢ (⌜γk.lm = .revocable⌝ -∗ leasetiming.clockTieXc γk.clk) -∗
      ghostMapAuth (GF := GF) γk.lp 1 (∅ : GMap w64 GName) -∗
      ghostMapAuth (GF := GF) γk.lt.pr 1 (∅ : GMap w64 (Rat × GName)) -∗
      monoListAuthOwn (GF := GF) γk.lt.rg 1 ([] : List (Rat × List w64)) ={E}=∗ leaseTimeInvK γk γs := by
  iintro #Htie Hlp Hpr Hrg
  imod inv_alloc promiseN E (promiseInvK (GF := GF) γk) $$ [Hlp] with #Hp
  · inext
    iunfold promiseInvK
    iexists ∅
    iframe Hlp
    iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2
    iempintro
  imod inv_alloc promoN E (promoInvK (GF := GF) γk γs) $$ [Hpr Hrg] with #Hr
  · inext
    iunfold promoInvK
    iexists ∅, []
    iframe Hpr Hrg
    isplitl
    · iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2
      iempintro
    isplitl
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
      itrivial
    ipureintro
    intro g hg
    exact absurd hg (List.not_mem_nil)
  imodintro
  iunfold leaseTimeInvK
  iframe Hp Hr
  iintro %hl
  iapply (leasetiming.clockTieXc_kv (GF := GF) γk γk.clk rfl)
  iapply Htie
  ipureintro; exact hl

end srvHF

end EtcdGrove
end Perennial
