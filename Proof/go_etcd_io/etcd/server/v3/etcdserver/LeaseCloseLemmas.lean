/-
**The lemmas of S9's close** (#90, the promise ghost, sessions pg101 on; `notes/lease-stage-b.md` pg90, pg96, pg97,
pg100): what `revokeExpiredLease` feeds `closeOkK_of_seal` from `Expired`'s seal. Defs tier (pure lemmas and
persistent-fact lemmas over the KV invariant and the lessor's pins); no spec, statement or invariant text.
- **The TTL agreement** (`kvLeases_ttl_agree`, pure): a lease's TTL in the fold's lease table is the same at two
  comparable prefixes, given the longer one's grant ids distinct (a lease leaves the table only by a revocation, and
  comes back only by a second grant of its id). Its use (`ttlRec_ttlK_agree`): a TTL record of the server's lessor
  (through the TTL pin `srvWlt`) and a `ttlK` of one lease agree, under an update at a mask holding `kvN` (the longer
  prefix's `Nodup`, `kvInv_grantIds_nodup`).
- **`hgr`'s grant arm** (`hgr_grantArm`, pg90's plan): `Expired`'s grant arm (the segment's first entry `x0`, a
  `.grant`, its `Wg` at the bound `τ0` of its reading, its deadline under S3 and its TTL record) bounds a grant promise
  by the seal: the stamp is `Wg`'s (`gs` agreement), the TTL `x0`'s (`ttlRec_ttlK_agree`), `promise_le_reach` at
  `x0`'s `entryOk` (`lease.xhistLb_entryOk`), then `renewTok_le_seal` at `renewTok_segFirst_grant`.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTimeGhost
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeasesOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GrantFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TtlKN

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- (#90 pg101, S9's close) **A lease's TTL is the same at two comparable prefixes**: the longer prefix's table holds
the lease at the shorter one's TTL, unless its id was granted between them (`kvRaftOfOn_table_mem`), which the longer
prefix's distinct grant ids exclude (the id, live at the shorter prefix, was granted in it: `kvLeases_grant_fresh`);
the table's ids are distinct (`kvRaftOfOn_table_nodup`). -/
theorem kvLeases_ttl_agree (γk : KVNames) {P Q : List EntryModel} (hpq : P <+: Q)
    (h0 : mvcc.LogNoLease γk.log0) (hrv : γk.lm = .revocable) (hnd : (logRevGrantIds γk.lm Q).Nodup)
    {id t1 t2 : w64} (h1 : (id, t1) ∈ kvLeases γk P) (h2 : (id, t2) ∈ kvLeases γk Q) : t1 = t2 := by
  obtain ⟨A, rfl⟩ := hpq
  have hQ : kvLeases γk (P ++ A) =
      (kvRaftOfOn γk.c0 γk.ch0 (kvFold γk P) (kvMaskFrom γk.c0 (kvAlarms γk.c0 P) (kvClaim γk P) A)).2.2 := by
    unfold kvLeases kvFold kvClaim
    rw [kvMask_append, kvRaftOfOn_append]
  rw [hQ] at h2
  rcases kvRaftOfOn_table_mem _ _ _ _ _ h2 with h | h
  · have hn : (kvLeases γk P).ids.Nodup := by
      unfold kvLeases kvFold; exact kvRaftOfOn_table_nodup _ _ _ _ List.nodup_nil
    have he := table_eq_of_id hn h1 h rfl
    exact (Prod.mk.inj he).2
  · exfalso
    have hA : id ∈ logRevGrantIds γk.lm A := by
      obtain ⟨e, he, -, hg⟩ := (mem_srvGrantLog _ _).1 h
      rw [hrv]
      apply mem_logRevGrantIds_kvMaskFrom (c₀ := γk.c0) (al := kvAlarms γk.c0 P) (c := kvClaim γk P)
      unfold logRevGrantIds; exact List.mem_filterMap.2 ⟨e, he, hg⟩
    have hP : id ∈ logRevGrantIds γk.lm P := by
      apply Classical.byContradiction
      intro hP
      exact kvLeases_grant_fresh γk P h0 hrv id hP
        (by unfold LeaseTable.ids; exact List.mem_map.2 ⟨(id, t1), h1, rfl⟩)
    unfold logRevGrantIds at hnd hA hP
    rw [List.filterMap_append] at hnd
    exact (List.nodup_append.1 hnd).2.2 id hP id hA rfl

/-- (#90 pg102, S9's close; `closeOkK_of_seal`'s `Hno`, the prefix below the claim's) **A lease live at a prefix, not
live at a longer one, and live again at a third, longer still, was granted twice**: the first prefix's liveness is a
grant in it (`kvLeases_grant_fresh`), the third's a grant past the second (`kvRaftOfOn_table_mem`), against the third
prefix's distinct grant ids. -/
theorem kvLeases_regrant_false (γk : KVNames) {Pw Pc P : List EntryModel} (hwc : Pw <+: Pc) (hcp : Pc <+: P)
    (h0 : mvcc.LogNoLease γk.log0) (hrv : γk.lm = .revocable) (hnd : (logRevGrantIds γk.lm P).Nodup) {id : w64}
    (hw : id ∈ (kvLeases γk Pw).ids) (hc : id ∉ (kvLeases γk Pc).ids) (hp : id ∈ (kvLeases γk P).ids) : False := by
  obtain ⟨A, rfl⟩ := hcp
  have hQ : kvLeases γk (Pc ++ A) =
      (kvRaftOfOn γk.c0 γk.ch0 (kvFold γk Pc) (kvMaskFrom γk.c0 (kvAlarms γk.c0 Pc) (kvClaim γk Pc) A)).2.2 := by
    unfold kvLeases kvFold kvClaim
    rw [kvMask_append, kvRaftOfOn_append]
  unfold LeaseTable.ids at hp
  obtain ⟨⟨i, t⟩, hm, hi⟩ := List.mem_map.1 hp
  simp only at hi
  subst hi
  rw [hQ] at hm
  rcases kvRaftOfOn_table_mem _ _ _ _ _ hm with h | h
  · exact hc (by unfold LeaseTable.ids; exact List.mem_map.2 ⟨(i, t), h, rfl⟩)
  · have hA : i ∈ logRevGrantIds γk.lm A := by
      obtain ⟨e, he, -, hg⟩ := (mem_srvGrantLog _ _).1 h
      rw [hrv]
      apply mem_logRevGrantIds_kvMaskFrom (c₀ := γk.c0) (al := kvAlarms γk.c0 Pc) (c := kvClaim γk Pc)
      unfold logRevGrantIds; exact List.mem_filterMap.2 ⟨e, he, hg⟩
    have hW : i ∈ logRevGrantIds γk.lm Pw := by
      apply Classical.byContradiction
      intro hW
      exact kvLeases_grant_fresh γk Pw h0 hrv i hW hw
    have hC : i ∈ logRevGrantIds γk.lm Pc := by
      obtain ⟨B, rfl⟩ := hwc
      unfold logRevGrantIds at hW ⊢
      rw [List.filterMap_append]
      exact List.mem_append_left _ hW
    unfold logRevGrantIds at hnd hA hC
    rw [List.filterMap_append] at hnd
    exact (List.nodup_append.1 hnd).2.2 i hC i hA rfl

/-- (#90 pg102, S9's close; `closeOkK_of_seal`'s `Hno`, pg101's T-pg101b) **No promise witness of an older claim
against `Wg`**: a witness prefix `Pw` (claim `c' < ε`, the lease live, comparable with `Wg`'s `P`) either extends the
prefix `Pc` ending with `ε`'s claim entry, whose claim it cannot be below (`kvClaim_mono_prefix`, `Pw` shorter than
`2^64`), or is a prefix of `Pc`, where the lease would have been granted twice (`kvLeases_regrant_false`). -/
theorem promiseWit_grant_false (γk : KVNames) {Pw Pc P : List EntryModel} {id c' : w64} {ε : Nat}
    (hcmp : Pw <+: P ∨ P <+: Pw) (hcp : Pc <+: P) (hlen : Pw.length < 2 ^ 64) (h0 : mvcc.LogNoLease γk.log0)
    (hrv : γk.lm = .revocable) (hnd : (logRevGrantIds γk.lm P).Nodup) (hc : lastIsClaim γk Pc ε)
    (hnin : id ∉ (kvLeases γk Pc).ids) (hin : id ∈ (kvLeases γk P).ids) (hw : kvClaim γk Pw = c')
    (hwin : id ∈ (kvLeases γk Pw).ids) (hlt : uint.nat c' < ε) : False := by
  have hclaim : Pc <+: Pw → False := fun h => by
    have hm := kvClaim_mono_prefix γk Pc Pw h hlen
    have h1 := hc.1
    rw [hw] at hm
    simp only [uint.Z, uint.nat] at hm h1 hlt
    omega
  rcases hcmp with h | h
  · rcases Nat.le_total Pw.length Pc.length with hl | hl
    · exact kvLeases_regrant_false γk (List.prefix_of_prefix_length_le h hcp hl) hcp h0 hrv hnd hwin hnin hin
    · exact hclaim (List.prefix_of_prefix_length_le hcp h hl)
  · exact hclaim (hcp.trans h)

end pure

theorem kvN_sub_promise : (↑kvN : CoPset) ⊆ (⊤ : CoPset) \ ↑promiseN := by
  intro x hx
  exact CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, fun hp =>
    ndot_ne_disjoint nroot (show "server_kv" ≠ "lease_promise" by decide) x ⟨hx, hp⟩⟩

theorem lessorTimeN_sub_promise : (↑lease.lessorTimeN : CoPset) ⊆ (⊤ : CoPset) \ ↑promiseN := by
  intro x hx
  exact CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, fun hp =>
    ndot_ne_disjoint nroot (show "lessor_time" ≠ "lease_promise" by decide) x ⟨hx, hp⟩⟩

section ttlKNagree
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- (the keep-alive TTL step, 2026-12-21, `ttl-design.md` A) **Two self-contained TTL facts of one lease agree**:
their prefixes are comparable, and the longer one's grant ids are distinct (`kvLeases_ttl_agree`). -/
theorem ttlKN_agree (γk : KVNames) (id t t' : w64) :
    ttlKN (GF := GF) γk id t ∗ ttlKN γk id t' ⊢ ⌜t = t'⌝ := by
  iintro ⟨#H1, #H2⟩
  iunfold ttlKN at H1 H2
  icases H1 with ⟨%P, %tr, #HP, %hP⟩
  icases H2 with ⟨%P', %tr', #HP', %hP'⟩
  ihave %Hc := mono_list_lb_valid γk.rlog P P' $$ HP HP'
  ipureintro
  obtain ⟨h1, hn1, h0, hrv, ht1⟩ := hP
  obtain ⟨h2, hn2, -, -, ht2⟩ := hP'
  rcases Hc with h | h
  · rw [ht1, ht2, kvLeases_ttl_agree γk h h0 hrv hn2 h1 h2]
  · rw [ht1, ht2, kvLeases_ttl_agree γk h h0 hrv hn1 h2 h1]

end ttlKNagree

section srv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- (#90 pg101, S9's close) **A TTL record of the server's lessor and a `ttlK` of one lease agree** (in a revocable
deployment): the record's TTL pin (`srvWlt`, after a step: the fact is pure, so the update strips it) and `ttlK` name
the lease at two comparable prefixes, whose longer one's grant ids are distinct (`kvInv_grantIds_nodup`), so the
two TTLs are one (`kvLeases_ttl_agree`). -/
theorem ttlRec_ttlK_agree (γ : ServerRaftNames) (γk : KVNames) (γl : GName) (id : w64) (T : Int) (t : w64)
    (E : CoPset) (hE : ↑kvN ⊆ E) (hrv : γk.lm = .revocable) (h0 : mvcc.LogNoLease γk.log0) :
    ⊢ kvInv (GF := GF) γ γk -∗ lease.lessorTtlPin γl (srvWlt γk) -∗ lease.ttlRec γl id T -∗ ttlK γk id t -∗
      |={E}=> ⌜T = sint.Z t⌝ := by
  iintro #Hinv #Hp #Hr #Ht
  ihave #HW := lease.ttlRec_pin γl (srvWlt γk) id T $$ [$Hp $Hr]
  ihave HX : iprop(▷ (∃ (P : List EntryModel) (tr : w64), monoListLbOwn γk.rlog P ∗
      ⌜(id, tr) ∈ kvLeases γk P ∧ T = sint.Z (lease.grantTTL γk.lt.mt tr)⌝)) $$ [HW]
  · inext
    ihave HW' := srvWlt_elim γk γl id T $$ HW
    iapply HW'
    ipureintro; exact hrv
  icases HX with >HX
  icases HX with ⟨%P, %tr, #HP, %hP⟩
  iunfold ttlK at Ht
  icases Ht with ⟨%P', %tr', #HP', %hP'⟩
  ihave %Hc := mono_list_lb_valid γk.rlog P P' $$ HP HP'
  rcases Hc with h | h
  · imod kvInv_grantIds_nodup γ γk P' E hE $$ Hinv HP' with %hnd
    imodintro
    ipureintro
    rw [hP.2, hP'.2, kvLeases_ttl_agree γk h h0 hrv hnd hP.1 hP'.1]
  · imod kvInv_grantIds_nodup γ γk P E hE $$ Hinv HP with %hnd
    imodintro
    ipureintro
    rw [hP.2, hP'.2, kvLeases_ttl_agree γk h h0 hrv hnd hP'.1 hP.1]

/-- (#90 pg101, S9's close; `closeOkK_of_seal`'s `hgr`, the grant arm, pg90's plan) **`Expired`'s grant arm bounds a
grant promise by the seal**: the segment's first entry `x0` is a `.grant` with `Wg` at `τ0'` (at most its reading's
real time) and, under S3, the deadline `x0.a.1 + x0.t·10⁹ ≤ x0.m`. A grant promise's stamp is `Wg`'s (`gs`
agreement), its TTL `x0`'s (`ttlRec_ttlK_agree`), so the promise is at most `x0`'s bound (`promise_le_reach`,
`entryOk`), which is at most the seal (`renewTok_le_seal`, `x0` a token of the sealed segment). -/
theorem hgr_grantArm (γ : ServerRaftNames) (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) (h : List lease.XEntry)
    (xs x0 : lease.XEntry) (τ0' : Rat) (hrv : γk.lm = .revocable) (h0 : mvcc.LogNoLease γk.log0)
    (hS3 : lease.xS3) (hf : lease.segFirst h ε = some x0) (hk : x0.kind = .grant) (hτ : τ0' ≤ (x0.a.2 : Rat))
    (hdl : lease.xS3 → sint.Z x0.a.1 + x0.t * 1000000000 ≤ x0.m) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvWPins γk γl -∗ lease.lessorRdInv γl -∗ lease.xhistLb γl id h -∗
      lease.sealed γl id ε (lease.segIdx h ε) xs -∗ lease.lessorWg γl id ε τ0' -∗ lease.ttlRec γl id x0.t -∗
      □ ∀ τ0 : Rat, ∀ t : w64, id ↪[γk.lt.gs]□ τ0 -∗ ttlK γk id t -∗
        □ (∀ Pc : List EntryModel, monoListLbOwn γk.rlog Pc -∗
          ⌜Pc.length < 2 ^ 64 → lastIsClaim γk Pc ε → id ∉ (kvLeases γk Pc).ids⌝) -∗
        |={(⊤ : CoPset) \ ↑promiseN}=> ⌜promiseUntilK τ0 t ≤ xs.E⌝ := by
  have hwg : lease.lessorTimePins (GF := GF) γl (srvW γk) (srvWp γk) (srvWg γk) ∗ lease.lessorWg γl id ε τ0' ⊢
      ▷ □ srvWg γk γl id ε τ0' :=
    lease.lessorWvAt_pin γl (srvW γk) (srvWp γk) (srvWg γk) 2 [id] ε τ0'
  rw [srvWPins_revocable γk γl hrv]
  iintro #Hinv ⟨#Hp, #Htp, -⟩ #Hri #Hlb #Hsl #Hwg #Hrec
  imodintro
  iintro %τ0 %t #Hg #Ht -
  ihave #HW := hwg $$ [$Hp $Hwg]
  ihave HEq : iprop(▷ ⌜τ0' = τ0⌝) $$ [HW Hg]
  · inext
    iunfold srvWg at HW
    icases HW with ⟨-, -, #Hs⟩
    ihave %Hv := ghostMapElem_agree id γk.lt.gs DFrac.discard DFrac.discard _ _ $$ Hs Hg
    ipureintro; exact Hv
  icases HEq with >%HEq
  subst HEq
  imod ttlRec_ttlK_agree γ γk γl id x0.t t _ kvN_sub_promise hrv h0 $$ Hinv Htp Hrec Ht with %ht
  imod lease.xhistLb_entryOk γl id h x0 _ lessorTimeN_sub_promise (lease.segAt_mem (lease.segFirst_mem hf))
    $$ [$Hri $Hlb] with %hok
  ihave #Htok := lease.renewTok_segFirst_grant γl id h ε x0 hf hk $$ Hlb
  imod lease.renewTok_le_seal γl id ε (lease.segIdx h ε) xs x0 _ lessorTimeN_sub_promise $$ [$Hri $Hsl $Htok]
    with %hle
  imodintro
  ipureintro
  have hpr := lease.promise_le_reach (a := x0.a) (T := x0.t * 1000000000) hτ (hdl hS3)
  unfold lease.entryOk at hok
  unfold promiseUntilK
  rw [← ht]
  rw [hok] at hle
  exact Rat.le_trans hpr hle

/-! ### The close (#90 pg102, pg101's plan) -/

instance srvWp_timeless (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) :
    Timeless (srvWp (GF := GF) γk γl id ε) := by
  unfold srvWp; infer_instance

instance srvWg_timeless (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) (τ0 : Rat) :
    Timeless (srvWg (GF := GF) γk γl id ε τ0) := by
  unfold srvWg; infer_instance

instance promoRecK_timeless (γk : KVNames) (c : w64) (τ : Rat) (γl : GName) :
    Timeless (promoRecK (GF := GF) γk c τ γl) := by
  unfold promoRecK; infer_instance

/-- (#90 pg102, S9's close; pg101's plan, T-pg101a/b) **`Expired`'s seal makes the revocation's `promisesPastUpTo`**
(under S3, with leases expiring): `closeOkK_of_seal` at the seal `xs` of the segment `segIdx h ε` (the epoch `ε` at
least the claim), its premises from `Expired`'s post, the server's pins (`srvWPins`) and the KV invariant:
- `Hseg`: `renewTok_le_seal`;
- `Hinc`: no token of another segment exists (`renewTok_other_seg_false`: the lessor's history has no `.grant` in an
  epoch begun with a `.promote`, ledger pg102 T-pg102b);
- `Hgr`: in the promote arm `Wp` against the grant promise's conjunct (`srvWp_grantNl_false`); in the grant arm
  `hgr_grantArm`;
- `Hold`: in the promote arm the start pin's `promoStartK` (`epochStart_ws`, `lessorWs_pin`), its record agreeing with
  the start (`epochStart_rec_agree`: the start's `D` is `γk.lt.D`), the TTL by `ttlRec_ttlK_agree`; in the grant arm no
  older promise (`promiseWit_grant_false` against `Wg`).
Then `promisesPastUpTo_mint`, with one later credit. -/
theorem promisesPast_of_seal (γ : ServerRaftNames) (γk : KVNames) (γl : GName) (id claim : w64) (ε : Nat)
    (xs : lease.XEntry) (h : List lease.XEntry) (τn : Rat) (hrv : γk.lm = .revocable)
    (h0 : mvcc.LogNoLease γk.log0) (hS3 : lease.xS3) (hcε : uint.nat claim ≤ ε)
    (hE : xs.E ≤ τn) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvWPins γk γl -∗ lease.lessorRdInv γl -∗ £ 1 -∗ £ 1 -∗ realTimeLbK γk τn -∗
      lease.sealed γl id ε (lease.segIdx h ε) xs -∗ lease.xhistLb γl id h -∗ lease.ttlRec γl id xs.t -∗
      (□ ∀ (n' : Nat) (x : lease.XEntry), ⌜n' ≠ lease.segIdx h ε⌝ -∗ lease.renewTok γl id ε n' x -∗
        |={(⊤ : CoPset) \ ↑promiseN}=> False) -∗
      (∃ x0 : lease.XEntry, ⌜lease.segFirst h ε = some x0⌝ ∗
        ((∃ (τs : Rat) (ms D : Int),
            ⌜x0.kind = .promote ∧ lease.firstInEpoch h ε = some x0 ∧ lease.floorOk τs D xs⌝ ∗
            □ lease.lessorWp γl id ε ∗ lease.epochStart γl ε τs ms D) ∨
          (∃ τ0 : Rat, ⌜x0.kind = .grant ∧ τ0 ≤ (x0.a.2 : Rat) ∧
              (lease.xS3 → sint.Z x0.a.1 + x0.t * 1000000000 ≤ x0.m)⌝ ∗
            □ lease.lessorWg γl id ε τ0 ∗ lease.ttlRec γl id x0.t))) -∗
      |={⊤}=> promisesPastUpTo γk id claim := by
  have hpins : srvWPins (GF := GF) γk γl ⊢ lease.lessorTimePins γl (srvW γk) (srvWp γk) (srvWg γk) ∗
      lease.lessorTtlPin γl (srvWlt γk) ∗ lease.lessorStartPin γl (srvWls γk) := by
    rw [srvWPins_revocable γk γl hrv]
  have hws : srvWls (GF := GF) γk γl ε ⊢ promoStartK γk γl ε := by
    unfold srvWls
    split
    · exact .rfl
    · contradiction
  have hwp : lease.lessorTimePins (GF := GF) γl (srvW γk) (srvWp γk) (srvWg γk) ∗ lease.lessorWp γl id ε ⊢
      ▷ □ srvWp γk γl id ε :=
    lease.lessorWvAt_pin γl (srvW γk) (srvWp γk) (srvWg γk) 1 [id] ε 0
  have hwg : ∀ τ0 : Rat, lease.lessorTimePins (GF := GF) γl (srvW γk) (srvWp γk) (srvWg γk) ∗
      lease.lessorWg γl id ε τ0 ⊢ ▷ □ srvWg γk γl id ε τ0 := fun τ0 =>
    lease.lessorWvAt_pin γl (srvW γk) (srvWp γk) (srvWg γk) 2 [id] ε τ0
  iintro #Hkv #Hpins #Hri Hlc Hlc' #Ht #Hsl #Hlb #Htr #Hinc Hx
  ihave ⟨#Hp, #Htp, #Hsp⟩ := hpins $$ Hpins
  ihave #Hkv' := Hkv
  iunfold kvInv at Hkv'
  icases Hkv' with ⟨-, -, #Hlt, -⟩
  iunfold leaseTimeInvK at Hlt
  icases Hlt with ⟨#Hpi, #Hpo, -⟩
  ihave #Hlen : iprop(□ (∀ P : List EntryModel, monoListLbOwn γk.rlog P -∗
      |={(⊤ : CoPset) \ ↑promiseN}=> ⌜P.length < 2 ^ 64⌝)) $$ []
  · imodintro
    iintro %P #HP
    imod (kvInv_rlogLb_len γ γk P _ kvN_sub_promise) $$ Hkv HP with %hlP
    imodintro
    ipureintro
    exact hlP
  ihave #Hseg : iprop(□ ∀ x : lease.XEntry, lease.renewTok γl id ε (lease.segIdx h ε) x -∗
      |={(⊤ : CoPset) \ ↑promiseN}=> ⌜x.E ≤ xs.E⌝) $$ []
  · imodintro
    iintro %x #Htok
    iapply (lease.renewTok_le_seal γl id ε (lease.segIdx h ε) xs x _ lessorTimeN_sub_promise)
    iframe Hri Hsl Htok
  icases Hx with ⟨%x0, %hf, Harm⟩
  icases Harm with (⟨%τs, %ms, %D, %hpk, #Hwp0, #Hst⟩ | ⟨%τ0', %hgk, #Hwg0, #Htr0⟩)
  · -- the promote arm: `Wp` at `ε`, and the start pin's promotion record
    ihave HA := hwp $$ [$Hp $Hwp0]
    icases HA with >#HA
    ihave #HA' := HA
    iunfold srvWp at HA'
    icases HA' with ⟨#Heo, -⟩
    imod (lease.epochStart_ws γl ε τs ms D ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hri $Hst] with HS
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc' HS with #HS
    ihave HX : iprop(▷ (∃ k : w64, ∃ τp : Rat, ⌜uint.nat k = ε ∧ τp ≤ τs ∧ D = γk.lt.D⌝ ∗ promoRecK γk k τp γl))
      $$ []
    · ihave H2 := lease.lessorWs_pin γl (srvWls γk) ε $$ [$Hsp $HS]
      inext
      icases H2 with #H2
      ihave H3 := hws $$ H2
      iunfold promoStartK at H3
      icases H3 with ⟨%k, %τp, %hk, #Hrec, #Hw⟩
      ihave ⟨%τs', %ms', #Her, %hle⟩ := Hw $$ %hS3
      ihave %hag := lease.epochStart_rec_agree γl ε τs ms D τs' ms' γk.lt.D $$ [$Hst $Her]
      iexists k, τp
      iframe Hrec
      ipureintro
      exact ⟨hk, hag.1 ▸ hle, hag.2.2⟩
    icases HX with >HX
    icases HX with ⟨%k, %τp, %hpr, #Hrec⟩
    obtain ⟨hk, hτp, hD⟩ := hpr
    subst hD
    ihave #Hgr : iprop(□ ∀ τ0 : Rat, ∀ t : w64, id ↪[γk.lt.gs]□ τ0 -∗ ttlK γk id t -∗
        □ (∀ Pc : List EntryModel, monoListLbOwn γk.rlog Pc -∗
          ⌜Pc.length < 2 ^ 64 → lastIsClaim γk Pc ε → id ∉ (kvLeases γk Pc).ids⌝) -∗
        |={(⊤ : CoPset) \ ↑promiseN}=> ⌜promiseUntilK τ0 t ≤ xs.E⌝) $$ []
    · imodintro
      iintro %τ0 %t - - #Hnl
      imod (srvWp_grantNl_false γk γl id ε _) $$ [$HA $Hnl $Hlen] with %hfl
      exact hfl.elim
    ihave #Httl : iprop(□ (∀ t : w64, ttlK γk id t -∗ |={(⊤ : CoPset) \ ↑promiseN}=> ⌜xs.t = sint.Z t⌝)) $$ []
    · imodintro
      iintro %t #Ht'
      imod (ttlRec_ttlK_agree γ γk γl id xs.t t _ kvN_sub_promise hrv h0) $$ Hkv Htp Htr Ht' with %he
      imodintro
      ipureintro
      exact he
    ihave #Hcl := closeOkK_of_seal γk γ γl id claim ε (lease.segIdx h ε) xs τn hcε hE $$ Hpo Heo Hseg Hinc Hgr []
    · ileft
      iexists k, τp, τs, γl
      isplitr
      · ipureintro; exact ⟨hk, hpk.2.2, hτp⟩
      isplitr
      · iexact Hrec
      iexact Httl
    imod (promisesPastUpTo_mint γk id claim τn) $$ Hpi Hlc Ht Hcl with #Hpp
    imodintro
    iexact Hpp
  · -- the grant arm: `Wg` at `ε`
    obtain ⟨hk, hτ, hdl⟩ := hgk
    ihave HB := hwg τ0' $$ [$Hp $Hwg0]
    icases HB with >#HB
    ihave #HB' := HB
    iunfold srvWg at HB'
    icases HB' with ⟨#Heo, ⟨%P, %Pc, #HP, %hP⟩, -⟩
    ihave #Hgr := hgr_grantArm γ γk γl id ε h xs x0 τ0' hrv h0 hS3 hf hk hτ hdl $$ Hkv Hpins Hri Hlb Hsl Hwg0 Htr0
    ihave #Hno : iprop(□ ∀ c' : w64, ⌜uint.nat c' < ε⌝ -∗ promiseWitK γk id c' -∗
        |={(⊤ : CoPset) \ ↑promiseN}=> False) $$ []
    · imodintro
      iintro %c' %hlt #Hw
      iunfold promiseWitK at Hw
      icases Hw with ⟨%Pw, #HPw, %hPw⟩
      ihave %Hc := mono_list_lb_valid γk.rlog Pw P $$ HPw HP
      imod Hlen $$ %Pw HPw with %hlw
      obtain ⟨-, hcp, hc, hnin, hin, hnd⟩ := hP
      exact (promiseWit_grant_false γk Hc hcp hlw h0 hrv hnd hc hnin hin hPw.1 hPw.2.1 hlt).elim
    ihave #Hcl := closeOkK_of_seal γk γ γl id claim ε (lease.segIdx h ε) xs τn hcε hE $$ Hpo Heo Hseg Hinc Hgr []
    · iright
      iexact Hno
    imod (promisesPastUpTo_mint γk id claim τn) $$ Hpi Hlc Ht Hcl with #Hpp
    imodintro
    iexact Hpp


/-- (the keep-alive TTL step, 2026-12-21, `ttl-design.md` A) **`ttlK` in a revocable deployment gives `ttlKN`**: the
prefix's grant ids distinct and the start log lease-free, from the KV invariant (`kvInv_grantIds_nodup`,
`kvInvOn_log0`). -/
theorem ttlKN_of_ttlK (γ : ServerRaftNames) (γk : KVNames) (id t : w64) (hrv : γk.lm = .revocable) :
    ⊢ kvInv (GF := GF) γ γk -∗ ttlK γk id t ={⊤}=∗ ttlKN γk id t := by
  iintro #Hinv #Ht
  iunfold ttlK at Ht
  icases Ht with ⟨%P, %tr, #HP, %hP⟩
  imod kvInv_grantIds_nodup γ γk P ⊤ (fun _ _ => CoPset.mem_full) $$ Hinv HP with %hnd
  imod kvInvOn_log0 γ γk $$ Hinv with %h0
  imodintro
  iunfold ttlKN
  iexists P, tr
  iframe HP
  ipureintro
  exact ⟨hP.1, hnd, h0, hrv, hP.2⟩

/-- (the keep-alive TTL step, 2026-12-21, `ttl-design.md` A) **A TTL record of the server's lessor gives `ttlKN`** (in a
revocable deployment): `ttlK_of_ttlRec` (a step, which the credit pays), then `ttlKN_of_ttlK`. -/
theorem ttlKN_of_ttlRec (γ : ServerRaftNames) (γk : KVNames) (γl : GName) (id ttl : w64) :
    ⊢ kvInv (GF := GF) γ γk -∗ lease.lessorTtlPin γl (srvWlt γk) -∗ lease.ttlRec γl id (sint.Z ttl) -∗ £ 1 -∗
      |={⊤}=> (⌜γk.lm = .revocable⌝ -∗ ttlKN γk id ttl) := by
  iintro #Hinv #Hp #Hr Hlc
  ihave Hk := ttlK_of_ttlRec γk γl id ttl $$ [$Hp $Hr]
  imod (lc_fupd_elim_later (E := ⊤)) $$ Hlc Hk with Hk
  by_cases hrv : γk.lm = .revocable
  · ihave #Ht := Hk $$ %hrv
    imod ttlKN_of_ttlK γ γk id ttl hrv $$ Hinv Ht with #Hn
    imodintro
    iintro -
    iexact Hn
  · imodintro
    iintro %h
    exact absurd h hrv

end srv

end EtcdGrove
end Perennial
