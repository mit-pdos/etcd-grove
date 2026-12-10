/-
**The lease timing's server-side invariants** (#90, the promise ghost's S4, 2026-12-10): the definitions the KV
invariant's lease-timing conjunct (`leaseTimeInvK`, in `kvInv`) is written in, moved down from `LeaseTimeGhost.lean`
(names and statements unchanged; CLAUDE.md "Import tiers": a definition a lower module needs moves down): the
promises' invariant `promiseInvK` (`γk.lp`'s authority, per lease id its event list, each event justified) and the
promotion records' invariant `promoInvK` (`γk.lt.pr`'s and `γk.lt.rg`'s authorities), with what they are written in
(`PEv`, `pevOk`, `promiseUntilK`, `promiseWitK`, `promoRecK`, `stampOkK`, `ttlK`, `promiseOkK`, `closeOkK`,
`pevOkK`). Their lemmas, the mints and the server's saved predicates stay in `LeaseTimeGhost.lean`.

Clock-free: the clock mirror (`clockTieInv`, `ClockMirror.lean`) is not part of `kvInv` (coordinator-E, #84
7586648442): it needs the clock extension's instances, which `kvInv` does not take; it is a separate persistent fact
the clock-reading lease paths take. Not yet here either: the epoch owners' authority (`γk.lt.eo`, S6: it belongs in
the KV invariant's body beside the claim arm that mints its tokens) and the grant stamps' (`γk.lt.gs`, S8).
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

/-- The promises' invariant's namespace. -/
def promiseN : Namespace := nroot .@ "lease_promise"
/-- The promotion records' invariant's namespace. -/
def promoN : Namespace := nroot .@ "lease_promo"

/-- **A promise**, `τ0 + t·10⁹/(1+ρ)`: a request sent at real time `τ0` or later, answered with TTL `t` seconds
(`etcd_dist.promiseUntil`'s value, in the lessor mints' form). -/
def promiseUntilK (τ0 : Rat) (t : w64) : Rat :=
  τ0 + ((sint.Z t * 1000000000 : Int) : Rat) / (1 + Clock.rho)

/-- **An event of a lease's promise list**: `(false, c, X)` a promise until `X` under the claim `c`; `(true, c, τn)` a
close: every promise under a claim `≤ c` is at most `τn`. -/
abbrev PEv := Bool × w64 × Rat

/-- **No promise above a close it is under** (prefix-closed: every lower bound carries it). -/
def pevOk (ps : List PEv) : Prop :=
  ∀ (c c' : w64) (τ X : Rat), (true, c, τ) ∈ ps → (false, c', X) ∈ ps → uint.Z c' ≤ uint.Z c → X ≤ τ

section srv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **(W), a promise's witness** (#90 s23, `tmp/s23-plan.md` §3; r28-srv (4)'s `Ok` fixed): a committed prefix `P` (a
lower bound of the requested log) whose latest claim is `c`, at which the lease `id` is live, and whose revocable-mode
grant ids are distinct (`kv_grantIds_nodup`'s fact, which the minter takes from the KV invariant). Every promise
carries it (`promiseOkK`, `validUntilUnderK`), so `promiseClaim.law` holds by definition (`promiseClaim_law_holds`). -/
def promiseWitK (γk : KVNames) (id c : w64) : IProp GF :=
  iprop(∃ P : List EntryModel, monoListLbOwn γk.rlog P ∗
    ⌜kvClaim γk P = c ∧ id ∈ (kvLeases γk P).ids ∧ (logRevGrantIds γk.lm P).Nodup⌝)

instance promiseWitK_persistent (γk : KVNames) (id c : w64) : Persistent (promiseWitK (GF := GF) γk id c) := by
  unfold promiseWitK; infer_instance

/-- **The promotion records' invariant** (§1.3): the records `R` (`c ↦ (τ, γl)`, each made inside a clock read at
`Promote`'s first reading: real time had reached `τ`, the claim's owner is `γl`, the claim committed) and the
registrations `G` (each a real time reached and the claims recorded then); a record not among a registration's
claims was made after it. -/
def promoInvK (γk : KVNames) : IProp GF :=
  iprop(∃ (R : GMap w64 (Rat × GName)) (G : List (Rat × List w64)),
    ghostMapAuth γk.lt.pr 1 R ∗ monoListAuthOwn γk.lt.rg 1 G ∗
    ([∗map] c ↦ r ∈ R, realTimeLbK γk r.1 ∗ uint.nat c ↪[γk.lt.eo]□ (some r.2 : Option GName) ∗
      ∃ P : List EntryModel, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = c⌝) ∗
    ([∗list] g ∈ G, realTimeLbK γk g.1) ∗
    ⌜∀ g ∈ G, ∀ (c : w64) (r : Rat × GName), R.lookup c = some r → c ∉ g.2 → g.1 ≤ r.1⌝)

/-- **The claim `c`'s promotion record**: its first reading's real time `τ`, its lessor `γl` (persistent). -/
def promoRecK (γk : KVNames) (c : w64) (τ : Rat) (γl : GName) : IProp GF := c ↪[γk.lt.pr]□ (τ, γl)

instance promoRecK_persistent (γk : KVNames) (c : w64) (τ : Rat) (γl : GName) :
    Persistent (promoRecK (GF := GF) γk c τ γl) := by
  unfold promoRecK; infer_instance

/-- **A registered real time `τ`, validated for the claim `k`** (persistent): every record existing at the
registration is of a claim `≤ k`, so every record of a claim `> k` was made later, at a real time `≥ τ`. -/
def stampOkK (γk : KVNames) (k : w64) (τ : Rat) : IProp GF :=
  iprop(∃ (i : Nat) (S : List w64), monoListIdxOwn γk.lt.rg i ((τ, S) : Rat × List w64) ∗
    ⌜∀ c ∈ S, uint.Z c ≤ uint.Z k⌝)

instance stampOkK_persistent (γk : KVNames) (k : w64) (τ : Rat) : Persistent (stampOkK (GF := GF) γk k τ) := by
  unfold stampOkK; infer_instance

/-- **The TTL of lease `id` is `t`** (persistent): at a committed prefix the lease is live with the requested TTL
`tr`, which the lessors clamp to the cluster's minimum (`grantTTL`, equal on every member, §6 point 3). -/
def ttlK (γk : KVNames) (id t : w64) : IProp GF :=
  iprop(∃ (P : List EntryModel) (tr : w64), monoListLbOwn γk.rlog P ∗
    ⌜(id, tr) ∈ kvLeases γk P ∧ t = lease.grantTTL γk.lt.mt tr⌝)

instance ttlK_persistent (γk : KVNames) (id t : w64) : Persistent (ttlK (GF := GF) γk id t) := by
  unfold ttlK; infer_instance

/-- **What a promise `(c, X)` of lease `id` is below** (§1.3, persistent): (#90 s23) its witness (W), `promiseWitK`;
(F) a registered time's floor, validated for `c`, at the lease's TTL; (S) a refresh's token of the epoch `c` on `c`'s
lessor (by `eo`), or the grant promise with its stamp. -/
def promiseOkK (γk : KVNames) (id c : w64) (X : Rat) : IProp GF :=
  iprop(promiseWitK γk id c ∗ (∃ (τ : Rat) (t : w64), stampOkK γk c τ ∗ ttlK γk id t ∗
      ⌜X ≤ τ + ((γk.lt.D + sint.Z t * 1000000000 : Int) : Rat) / (1 + Clock.rho)⌝) ∗
    ((∃ (γl : GName) (n : Nat) (x : lease.XEntry), uint.nat c ↪[γk.lt.eo]□ (some γl : Option GName) ∗
        lease.renewTok γl id (uint.nat c) n x ∗ ⌜X ≤ x.E⌝) ∨
      (∃ (τ0 : Rat) (t : w64), id ↪[γk.lt.gs]□ τ0 ∗ ttlK γk id t ∗ ⌜X = promiseUntilK τ0 t⌝)))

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
path reads them from. Allocated with the KV invariant (`kvInvOn_alloc_boot`), at empty states. -/
def leaseTimeInvK (γk : KVNames) : IProp GF :=
  iprop(inv promiseN (promiseInvK γk) ∗ inv promoN (promoInvK γk))

instance leaseTimeInvK_persistent (γk : KVNames) : Persistent (leaseTimeInvK (GF := GF) γk) := by
  unfold leaseTimeInvK; infer_instance

/-- **The lease timing's invariants at empty states**: from the authorities of the promises' map `γk.lp`, the
promotion records' map `γk.lt.pr` and the registrations' list `γk.lt.rg`, each empty (the starts allocate the three
names fresh, `kvInvOn_alloc_boot`'s callers). -/
theorem leaseTimeInvK_alloc (γk : KVNames) (E : CoPset) :
    ⊢ ghostMapAuth (GF := GF) γk.lp 1 (∅ : GMap w64 GName) -∗
      ghostMapAuth (GF := GF) γk.lt.pr 1 (∅ : GMap w64 (Rat × GName)) -∗
      monoListAuthOwn (GF := GF) γk.lt.rg 1 ([] : List (Rat × List w64)) ={E}=∗ leaseTimeInvK γk := by
  iintro Hlp Hpr Hrg
  imod inv_alloc promiseN E (promiseInvK (GF := GF) γk) $$ [Hlp] with #Hp
  · inext
    iunfold promiseInvK
    iexists ∅
    iframe Hlp
    iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2
    iempintro
  imod inv_alloc promoN E (promoInvK (GF := GF) γk) $$ [Hpr Hrg] with #Hr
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

end srvHF

end EtcdGrove
end Perennial
