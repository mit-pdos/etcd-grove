/-
The apply package's lessor contract (`apply.isApplyLessor`) of the real lessor, from the
lessor's proofs (2026-10-13, unit 9 of the backend). Lean-first (no Rocq counterpart); see
`Proof/go_etcd_io/etcd/server/v3/lease/InvLessor.lean` and `LessorBackend.lean`.

`isApplyLessor_of_lessorInv`: the lessor at `lp` (`lease.lessorInv`, its configuration
`lease.lessorCfg`, its backend `lease.lessorBackend`, a contract on the backend's `Lease` bucket
under the batch lock) meets the contract's `isTxnLessor` (unit 8), `Grant`, `Checkpoint` and (the
lease-revoke plan, 2026-10-31) `Revoke` clauses (proved: `revokeClause_of_lessorInv`, with the
laws it rests on, `leasesKnown_revoke`, `leaseDels_notLive`); its `Lookup` clause
is the theorem's premise (stated as in the contract). The lessor's errors are the package's
`errors.New` variables (`lease.leaseErrVar`, the shape of `errVarLeaf`): `applyErrIs`. (The mvcc
merge, 2026-11-06) Over mvcc's API: the store's name `γ`, the backend `B` the tie `BT` names, the
rest resource's lens `revokeLens`, the lessor's restated `Grant`/`Checkpoint`/`Revoke` specs.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorContract
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.LessorDomain
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Checkpoint
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__TTL
public import Proof.go_etcd_io.etcd.server.v3.lease.RevokeAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RangeModel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3
open mvcc.api (MvccName mvccLeases mvccDeleter)

/-- **No key on the lease, no deletion.** -/
theorem leaseDels_nil [GooseExts] (s : List EtcdKv) (id : w64) (h : ∀ v ∈ s, v.lease ≠ id) :
    mvcc.leaseDels s id = [] := by
  unfold mvcc.leaseDels mvcc.leaseDelKeys
  split
  · rfl
  · rw [List.filter_eq_nil_iff.2 (fun v hv => by simpa using h v hv)]; rfl

/-- After deleting the keys `ks`, a key-value is one of before, of a key not in `ks`. -/
theorem mem_applyDels [GooseExts] (r : w64) (ks : List GoString) :
    ∀ (s : List EtcdKv) (v : EtcdKv), v ∈ mvcc.applyChanges r s (ks.map mvcc.Change.del) →
      v ∈ s ∧ v.key ∉ ks := by
  induction ks with
  | nil => intro s v h; exact ⟨h, by simp⟩
  | cons k ks ih =>
    intro s v h
    have h' : mvcc.applyChanges r s ((k :: ks).map mvcc.Change.del) =
        mvcc.applyChanges r (mvcc.applyChange r s (.del k)) (ks.map mvcc.Change.del) := rfl
    rw [h'] at h
    obtain ⟨hv, hk⟩ := ih _ v h
    simp only [mvcc.applyChange, List.mem_filter] at hv
    obtain ⟨hv, hne⟩ := hv
    refine ⟨hv, ?_⟩
    simp only [List.mem_cons, not_or]
    exact ⟨by simpa using hne, hk⟩

/-- After the revocation of `id`, no key-value has lease `id` (unless `0`), and each was there. -/
theorem mem_revokeLog [GooseExts] (log : mvcc.Log) (id : w64) (v : EtcdKv)
    (h : v ∈ mvcc.stateAfter (revokeLog log id)) :
    v ∈ mvcc.stateAfter log ∧ (id ≠ W64 0 → v.lease ≠ id) := by
  unfold revokeLog at h
  rw [txn.stateAfter_commitLog] at h
  obtain ⟨hv, hk⟩ := mem_applyDels _ _ _ v h
  refine ⟨hv, fun h0 hl => hk ?_⟩
  unfold mvcc.leaseDelKeys
  rw [if_neg h0]
  exact List.mem_map.2 ⟨v, List.mem_filter.2 ⟨hv, by simp [hl]⟩, rfl⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- A lessor error is one `errors.Is` can take. -/
theorem lessorErrIs_applyErrIs (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lease.lessorErrIs err ⊢ applyErrIs err := by
  iintro ⟨#Hpkg, #Herr⟩
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hli with ⟨#Hnf, #Hex, #Htl, -⟩
  iunfold lease.lessorErrIs at Herr
  icases Herr with ⟨%g, %e, %Hg, #Hge, %He⟩
  ihave #Hv : errVarLeaf (GF := GF) g $$ []
  · rcases Hg with rfl | rfl | rfl
    · iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at Hnf
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact Hnf
    · iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at Hex
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact Hex
    · iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at Htl
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact Htl
  iapply errVar_applyErrIs g err $$ Hv
  iexists e; iframe Hge; ipureintro; exact He

/-- **Every lease of the state live after the revocation** (without `id`). -/
theorem leasesKnown_revoke (L : List w64) (log : mvcc.Log) (id : w64) :
    txn.leasesKnown (GF := GF) L (mvcc.stateAfter log) ⊢
      txn.leasesKnown (L.filter (· != id)) (mvcc.stateAfter (revokeLog log id)) := by
  iintro #HK
  iunfold txn.leasesKnown at HK
  iunfold txn.leasesOk at HK
  iunfold txn.leasesKnown
  iunfold txn.leasesOk
  iintro !> %l %hl
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl
  obtain ⟨hv', hne⟩ := mem_revokeLog log id v hv
  ihave H := HK $$ %v.lease %(List.mem_map_of_mem hv')
  iunfold txn.leaseOk at H
  iunfold txn.leaseOk
  icases H with %H
  ipureintro
  rcases H with H | H
  · exact Or.inl H
  · by_cases h0 : v.lease = W64 0
    · exact Or.inl h0
    · right
      refine List.mem_filter.2 ⟨H, ?_⟩
      have : v.lease ≠ id := by
        intro e; exact hne (by rw [← e]; exact h0) e
      simpa using this

/-- **A lease not live has no key** (the state's leases are live or `0`). -/
theorem leaseDels_notLive (L : List w64) (log : mvcc.Log) (id : w64) (hid : id ∉ L) :
    txn.leasesKnown (GF := GF) L (mvcc.stateAfter log) ⊢
      ⌜mvcc.leaseDels (mvcc.stateAfter log) id = []⌝ := by
  iintro #HK
  by_cases hex : ∃ v ∈ mvcc.stateAfter log, v.lease = id
  · obtain ⟨v, hv, hvl⟩ := hex
    iunfold txn.leasesKnown at HK
    iunfold txn.leasesOk at HK
    ihave H := HK $$ %v.lease %(List.mem_map_of_mem hv)
    iunfold txn.leaseOk at H
    icases H with %H
    ipureintro
    rw [hvl] at H
    rcases H with H | H
    · unfold mvcc.leaseDels mvcc.leaseDelKeys; rw [if_pos H]; rfl
    · exact absurd H hid
  · ipureintro; exact leaseDels_nil _ _ (fun v hv h => hex ⟨v, hv, h⟩)


/-- The API's deleter is persistent (its body: a pure fact and a persistent triple; the API
registers no instance). -/
instance mvccDeleter_persistent (rd : GoFunc) (γ : MvccName) :
    Persistent (mvccDeleter (GF := GF) rd γ) := by
  unfold mvccDeleter; infer_instance

/-- **The rest resource lends a revocation the lessor's buckets** (the lease-revoke plan; the mvcc
merge, 2026-11-06: over mvcc's API, at the backend `B` the tie `BT` names, in place of mvcc's
`storeRb γ` at `γ.kb`): the `Lease` bucket's part of the tracked buckets (`rbPart`, with the
parameters' `leaseParams`) and the lessor's half of `le.b` on `B`, given back at any buckets agreeing
with the model's off `lease` (and keeping `lease` present). The server's is `SnapRO`'s
`srvRestOwnH_lens_revoke` at its tie `srvBkTie d`. -/
def revokeLens (lp : Loc) (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF)
    (Own : mvcc.KBReal → backend.Data → IProp GF := fun B => backend.rbPart B.γB (· = mvcc.leaseName)) : IProp GF :=
  iprop(□ ∀ (B : mvcc.KBReal) (rs : RestM), BT B -∗ RO rs -∗
    BT B ∗ Own B rs.bk ∗ ⌜mvcc.leaseParams B.P⌝ ∗
      lease.lessorBeOn lp B.be ∗
      (∀ bk, ⌜∀ n, n ≠ mvcc.leaseName → bk.lookup n = rs.bk.lookup n⌝ -∗
        ⌜(rs.bk.lookup mvcc.leaseName).isSome → (bk.lookup mvcc.leaseName).isSome⌝ -∗
        Own B bk ∗ lease.lessorBeOn lp B.be -∗
        RO { rs with bk := bk }))

instance revokeLens_persistent (lp : Loc) (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF)
    (Own : mvcc.KBReal → backend.Data → IProp GF) :
    Persistent (revokeLens lp BT RO Own) := by
  unfold revokeLens; infer_instance

/-- **The Revoke clause of the real lessor** (the lease-revoke plan's D3; the mvcc merge,
2026-11-06: over mvcc's API, `lease.lessor.Revoke.spec` as restated, the deleter `rdOwn ∗
mvccDeleter` in place of `lean`'s `lease.rdAt`, the store's name `γ` in place of its location and
internal names): the lessor `lp` (its invariant at the store's lessor names `mvccLeases γ`) and the
rest resource's lens (`revokeLens`). The state's size premise is the clause's own (passed on). -/
theorem revokeClause_of_lessorInvAt
    (Own : mvcc.KBReal → mvcc.KBReal → IProp GF → backend.Data → IProp GF)
    (Close : mvcc.KBReal → GoString → IProp GF → IProp GF → IProp GF)
    (D : Option (IProp GF)) (hRv : ∀ d, lease.lessor.Revoke.specAt (Own d) (Close d) D)
    (lp : Loc) (γ : MvccName) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc)
    (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      lease.lessorInv lp (mvccLeases γ) ∗ revokeLens lp BT RO (fun B => Own B B (Pk B)) ⊢
      revokeClause ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty, #lp⟩ γ Pk f BT
        RO Close D := by
  iintro ⟨#Hpkg, #Hmpkg, #Hinv, #Hlens⟩
  iunfold revokeClause
  iintro !> %id %σ₀ %L %rs %q %B %Pre %Q %Y %w %Φ !>
    ⟨Hmr, ⟨%rd, Hro, #Hdel⟩, #Hrev, Hbk, #Hhook, HBT, HPre, Htr, %Hpure, Hau, Hown, %Hwd, Hrvk, #HK, HRO⟩ HΦ
  iunfold revokeLens at Hlens
  icases Hlens $$ %B %rs HBT HRO with ⟨HBT, Hrb, %hlp, Hbe, Hcl⟩
  -- ((R-a), 2026-12-08) the clause is the lessor spec's (S) shape: passed through
  iapply (hRv B lp γ id rd q B (Pk B) f σ₀ L rs.bk Pre Q Y w) $$
    [Hmr Hro Hbk HPre Htr Hau Hown Hrvk Hrb Hbe]
  · iframe Hmr Hro Hbk HPre Htr Hau Hown Hrvk Hrb Hbe Hpkg Hmpkg Hinv Hrev Hdel Hhook
    ipureintro; exact ⟨Hpure, hlp, Hwd⟩
  iintro !> %err ⟨Hmr, Hro, Hbk, Hbe, Hcase⟩
  icases Hcase with
    (⟨%Hnin, ⟨%e, #He, %Herr⟩, HPre, Hown, Hrvk, Hrb⟩ |
     ⟨%Hok, HY, Hown, Hrvk, Hrb⟩)
  · -- not live: nothing changed
    ihave %hD := leaseDels_notLive L σ₀.log id Hnin $$ HK
    iapply HΦ
    iframe Hmr Hbk HBT
    isplitl [Hro]
    · iexists rd; iframe Hro Hdel
    isplitr
    · iapply lessorErrIs_applyErrIs err $$ [$Hpkg]
      iunfold lease.lessorErrIs
      iexists go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound, e
      iframe He
      ipureintro; exact ⟨Or.inl rfl, Herr⟩
    ileft
    isplitr
    · ipureintro; exact ⟨Hnin, hD⟩
    isplitr
    · iexists e; iframe He; ipureintro; exact Herr
    iframe HPre Hown Hrvk HK
    iapply Hcl $$ %rs.bk %(fun _ _ => rfl) %(fun h => h) [$Hrb $Hbe]
  · -- live: the keys deleted, the record deleted
    obtain ⟨hid, rfl⟩ := Hok
    iapply HΦ
    iframe Hmr Hbk HBT
    isplitl [Hro]
    · iexists rd; iframe Hro Hdel
    isplitr
    · iapply applyErrIs_nil
    iright
    isplitr
    · ipureintro; exact ⟨hid, rfl⟩
    iframe HY Hown Hrvk
    isplitr
    · iapply leasesKnown_revoke L σ₀.log id $$ HK
    rw [show restRevoke id rs = { rs with bk := mvcc.rbDel rs.bk mvcc.leaseName (u64Le id).reverse }
      from rfl]
    iapply Hcl $$ %(mvcc.rbDel rs.bk mvcc.leaseName (u64Le id).reverse)
      %(fun n hn => by unfold mvcc.rbDel; rw [GMap.lookup_insert_ne _ _ (Ne.symm hn)])
      %(fun _ => by simp [mvcc.rbDel]) [$Hrb $Hbe]

theorem revokeClause_of_lessorInv (hRv : lease.lessor.Revoke.spec (GF := GF) (hG := hG))
    (lp : Loc) (γ : MvccName) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc)
    (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      lease.lessorInv lp (mvccLeases γ) ∗ revokeLens lp BT RO ⊢
      revokeClause ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty, #lp⟩ γ Pk f BT
        RO :=
  revokeClause_of_lessorInvAt
    (fun _ B _ => backend.rbPart B.γB (· = mvcc.leaseName))
    (fun _ _ P Y => iprop(|={⊤}=> P ∗ Y)) none (fun _ => hRv) lp γ Pk f BT RO

/-- **The apply package's lessor contract, of the real lessor** at `lp` (the mvcc merge,
2026-11-06: over mvcc's API, at the store's name `γ`, the batch lock `Pk B` of the backend `B` the
tie `BT` names, the hook `f`; `lean`'s `lessorBackend` shape with the lent part `Ln`): its
`isTxnLessor`, `Grant` and `Checkpoint` from the proofs, its `Revoke` from
`revokeClause_of_lessorInv`. (Its `Lookup` clause, a premise until prove-ps2-newlessor5, 2026-11-21, deleted
with `isApplyLessor`'s.) Premises, per backend `B` the tie names:
the lessor's backend contract (`lessorBackend`) with the backend's write-back token `bkWT B` per
write, its half of `le.b` on `B` lent (`lessorBeOn lp B.be`), the reader token `bkRT B` lent and the
`Lease` bucket's part of the tracked buckets; `Grant` takes the last two from the rest resource
`RO` through the revocation's lens (`revokeLens`) and gives them back at the record put;
`Checkpoint` from the write right `RW`, given back at any buckets keeping `lease` present (R4,
2026-11-07: until then at any buckets, which the server's `srvRestRWH` does not meet: its rest
buckets present, `restPresent`; the checkpoint puts into `lease`). (I-L; G1, D67 lead 21) At the backend clause's put right `RbP B`: `Grant`'s from
the lease's grant (`leaseGranted`), `Checkpoint`'s from the write right's lens. -/
theorem isApplyLessor_of_lessorInvP
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    (lp : Loc) (γ : MvccName) (mt : w64) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc)
    (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF) (RW : IProp GF)
    (RbP : mvcc.KBReal → GMap GoString backend.BktData → GoString → GoString → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      revokeLens lp BT RO ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lease.lessorInv lp (mvccLeases γ) ∗ lease.lessorCfg lp ∗
      -- (#90 pg57 (2)) the lessor's minimum TTL `mt` (`Grant`'s TTL is `grantTTL mt`)
      lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
      □ (∀ B : mvcc.KBReal, BT B -∗ grantBackend B (Pk B) -∗ BT B ∗
        lease.lessorBackend lp (Pk B) #f (bkWT B) (lease.lessorBeOn lp B.be) (bkRT B)
          (backend.rbPart B.γB (· = mvcc.leaseName)) (RbP B) (backend.rtHeldBL B.γB B.P B.be)) ∗
      □ (∀ (B : mvcc.KBReal) (id : w64) r kb vb, lease.leaseGranted (mvccLeases γ) id -∗ RbP B r kb vb) ∗
      □ (∀ B : mvcc.KBReal, BT B -∗ RW -∗ BT B ∗
        lease.lessorBackend lp (Pk B) #f (bkWT B) (lease.lessorBeOn lp B.be) (bkRT B)
          (backend.rbPart B.γB (· = mvcc.leaseName)) (RbP B) (backend.rtHeldBL B.γB B.P B.be) ∗
        lease.lessorBeOn lp B.be ∗ (∀ r0 kb vb, RbP B r0 kb vb) ∗
        ∃ r, backend.rbPart B.γB (· = mvcc.leaseName) r ∗
          (∀ r', ⌜(r.lookup mvcc.leaseName).isSome → (r'.lookup mvcc.leaseName).isSome⌝ -∗
            lease.lessorBeOn lp B.be -∗ backend.rbPart B.γB (· = mvcc.leaseName) r' -∗ RW)) ⊢
      isApplyLessor (lease.lessorIface lp) γ mt Pk f BT RO RW := by
  iintro ⟨#Hmpkg, #Hlens, #Hpkg, #Hinv, #Hcfg, #Hmtc, #Hbe0, #HgrP, #HRW⟩
  iunfold isApplyLessor
  isplitl []
  · iapply lease.isTxnLessor_of_lessorInv hGL hAt hDt hSRD hLk lp (mvccLeases γ) $$ [$Hpkg $Hinv]
  iexists (interface.mk (go.GoType.PointerType lease.lessor.ty) #lp)
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %id %ttl %L %I %B %rs %Pre %Q %Post %U %w %ε %τ0 %D %Φ !> ⟨#Hgb, Hcs, Hown, Hrvk, Hwt, Hrt, HBT, #Hgr,
      HRO, HU, HUf, Heh, #Hrb, Hwg, #HttlA⟩ HΦ
    -- (#90 S8c, (B′)) the TTL wand at the lessor's cell (`Grant.spec`'s), from the triple's at `mt`
    ihave #HttlW : iprop(□ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ ∀ mt' : w64,
        lease.lF go!"minLeaseTTL" lp ↦□ mt' -∗ lease.ttlRec (mvccLeases γ) id (sint.Z (lease.grantTTL mt' ttl)))) $$ []
    · iintro !> %hok %mt' #Hmt'
      ihave %Hmteq := typedPointsto_agree_wand _ _ _ _ _ $$ Hmtc Hmt'
      subst Hmteq
      iapply HttlA
      ipureintro; exact hok
    iunfold revokeLens at Hlens
    icases Hlens $$ %B %rs HBT HRO with ⟨HBT, Hrb, %hlp, Hbe, Hcl⟩
    icases Hbe0 $$ %B HBT Hgb with ⟨HBT, #Hbd⟩
    iapply (hGrant D lp (mvccLeases γ) id ttl L I (Pk B) f (bkWT B) (lease.lessorBeOn lp B.be)
      (bkRT B) (backend.rbPart B.γB (· = mvcc.leaseName)) (RbP B) rs.bk
      Pre Q Post U w ε τ0 (backend.rtHeldBL B.γB B.P B.be)) $$ [Hcs Hown Hrvk Hwt Hrt Hbe Hrb HU HUf Heh Hwg]
    · iframe; iframe #
      -- (D11 (b) slice 4; G1, D67 lead 21) the put right, from the lease's grant
      iintro - %_ -
      iapply HgrP $$ Hgr
    iintro !> %l %err ⟨Hrt, Hbe, Heh, (⟨%Hne, #Herr, Hown, Hrvk, HPre, Hrb, HU⟩ |
      ⟨%Hok, Hown, Hrvk, HPost, #HID, #Hlive, ⟨%mtg, #Hmt, #Ht, Hrb, HU, #Hreq⟩⟩)⟩
    · iapply HΦ
      iframe Hrt HBT Heh
      isplitr
      · iapply lessorErrIs_applyErrIs err $$ [$Hpkg $Herr]
      ileft
      iframe HPre Hown Hrvk Herr HU
      isplitr
      · ipureintro
        refine ⟨Hne.1, ?_⟩
        rintro ⟨h1, h2, h3⟩
        rcases Hne.2 with h | h | h
        · exact h1 h
        · omega
        · exact h3 h
      iapply Hcl $$ %rs.bk %(fun _ _ => rfl) %(fun h => h) [$Hrb $Hbe]
    · obtain ⟨Herr, Hln, Hid0, Httl, Hnin⟩ := Hok
      subst Herr
      -- the lessor's minimum at most `MaxLeaseTTL` (`lessorCfg`'s cell, the one `Grant` read)
      ihave #Hcfg' := Hcfg
      iunfold lease.lessorCfg at Hcfg'
      icases Hcfg' with ⟨%mt0, %cpp0, %cl0, %ci0, %lg0, %rr0, #Hmt0, %Hmtb, -⟩
      ihave %Hmteq := typedPointsto_agree_wand _ _ _ _ _ $$ Hmt0 Hmt
      subst Hmteq
      ihave %Hmteq' := typedPointsto_agree_wand _ _ _ _ _ $$ Hmtc Hmt0
      subst Hmteq'
      iapply HΦ
      iframe Hrt HBT Heh
      isplitr
      · iapply applyErrIs_nil
      iright
      iframe HPost Hown Hrvk Hlive HU Hreq
      isplitr
      · ipureintro; exact ⟨rfl, Hid0, Httl, Hnin⟩
      isplitr
      · iunfold leaseTTLIs
        iframe HID
        isplitr
        · ipureintro; exact Hln
        iintro !> %Φ' !> - HΦ'
        iapply (hTTL l _ DFrac.discard) $$ [$Hpkg $Ht]
        iintro !> Ht'
        iapply HΦ'; iexact Ht'
      iexists (lease.grantTTL mt ttl)
      iframe Ht
      isplitr
      · ipureintro
        refine ⟨lease.grantTTL_ge mt ttl, ?_, rfl⟩
        unfold lease.grantTTL maxLeaseTTL
        split <;> omega
      rw [show restGrantT id (lease.grantTTL mt ttl) rs = { rs with bk := (mvcc.rbSet rs.bk mvcc.leaseName (u64Le id).reverse (lease.leaseEnc id (lease.grantTTL mt ttl) (W64 0))) } from rfl]
      iapply Hcl $$ %(mvcc.rbSet rs.bk mvcc.leaseName (u64Le id).reverse
          (lease.leaseEnc id (lease.grantTTL mt ttl) (W64 0)))
        %(fun n hn => by unfold mvcc.rbSet; rw [GMap.lookup_insert_ne _ _ (Ne.symm hn)])
        %(fun _ => by simp [mvcc.rbSet]) [$Hrb $Hbe]
  isplitr
  · -- `Revoke` (the lease-revoke plan)
    iintro !> %D
    iapply revokeClause_of_lessorInvAt
      (fun _ B _ => backend.rbPart B.γB (· = mvcc.leaseName))
      (fun _ _ P Y => iprop(|={⊤}=> P ∗ Y)) D (fun _ => hRv D) lp γ Pk f BT RO
    iframe Hpkg Hmpkg Hinv Hlens
  · iintro !> %id %rem %B %Pre %Q %Post %Φ !> ⟨Hcs, Hwt, Hrt, HBT, Hrw, %Hrem0⟩ HΦ
    icases HRW $$ %B HBT Hrw with ⟨HBT, #Hbd, Hbe, HRbP, %r, HRb, Hcl⟩
    iapply (hCk lp (mvccLeases γ) id rem (Pk B) f (bkWT B) (lease.lessorBeOn lp B.be) (bkRT B)
      (backend.rbPart B.γB (· = mvcc.leaseName)) (RbP B) r Pre Q Post
      (backend.rtHeldBL B.γB B.P B.be))
      $$ [Hcs Hwt Hrt Hbe HRb HRbP]
    · iframe; iframe #
      isplitl [HRbP]
      · iintro %_; iapply HRbP
      ipureintro; exact Hrem0
    iintro !> %err ⟨Hrt, Hbe, %He, HPP⟩
    subst He
    iapply HΦ
    iframe Hrt HBT
    ihave #Hnil := applyErrIs_nil (GF := GF)
    icases HPP with (⟨HPost, %t, HRb⟩ | ⟨HPre, HRb⟩)
    · ihave Hrw := Hcl $$ %_ %(fun _ => by simp [mvcc.rbSet]) Hbe HRb
      iframe Hrw Hnil
      ileft; iexact HPost
    · ihave Hrw := Hcl $$ %_ %(fun h => h) Hbe HRb
      iframe Hrw Hnil
      iright; iexact HPre


/-- `isApplyLessor_of_lessorInvP` at the put right `True` (the backend's default `Pr`). -/
theorem isApplyLessor_of_lessorInv
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    (lp : Loc) (γ : MvccName) (mt : w64) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc)
    (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF) (RW : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      revokeLens lp BT RO ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lease.lessorInv lp (mvccLeases γ) ∗ lease.lessorCfg lp ∗
      lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
      □ (∀ B : mvcc.KBReal, BT B -∗ BT B ∗
        lease.lessorBackend lp (Pk B) #f (bkWT B) (lease.lessorBeOn lp B.be) (bkRT B)
          (backend.rbPart B.γB (· = mvcc.leaseName)) (fun _ _ _ => iprop(True)) (backend.rtHeldBL B.γB B.P B.be)) ∗
      □ (∀ B : mvcc.KBReal, BT B -∗ RW -∗ BT B ∗ lease.lessorBeOn lp B.be ∗
        ∃ r, backend.rbPart B.γB (· = mvcc.leaseName) r ∗
          (∀ r', ⌜(r.lookup mvcc.leaseName).isSome → (r'.lookup mvcc.leaseName).isSome⌝ -∗
            lease.lessorBeOn lp B.be -∗ backend.rbPart B.γB (· = mvcc.leaseName) r' -∗ RW)) ⊢
      isApplyLessor (lease.lessorIface lp) γ mt Pk f BT RO RW := by
  iintro ⟨#Hmpkg, #Hlens, #Hpkg, #Hinv, #Hcfg, #Hmtc, #Hbe0, #HRW⟩
  iapply isApplyLessor_of_lessorInvP hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv lp γ mt Pk f BT RO RW
    (fun _ _ _ _ => iprop(True))
  iframe Hmpkg Hlens Hpkg Hinv Hcfg Hmtc
  isplitr
  · iintro !> %B HBT -
    iapply Hbe0 $$ %B HBT
  isplitr
  · iintro !> %_ %_ %_ %_ %_ -; itrivial
  iintro !> %B HBT Hrw
  icases HRW $$ %B HBT Hrw with ⟨HBT, Hbe, %r, HRb, Hcl⟩
  icases Hbe0 $$ %B HBT with ⟨HBT, #Hbd⟩
  iframe HBT Hbd Hbe
  isplitr
  · iintro %_ %_ %_; itrivial
  iexists r
  iframe HRb Hcl
end proof

end apply
end EtcdGrove
end Perennial
