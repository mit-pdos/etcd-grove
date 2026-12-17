/-
**authlease's lessor-side refusals.** The history of an attachment protects the key for as
long as the lease is live. A separate holdsFrom premise can rule out a passed keys verdict.
Expiry can invalidate that premise even before the main thread permits revocation.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseCell
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LessorFollows
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheck

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_authlease

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std go_etcd_io.etcd.server.v3.etcdserver client

/-! ### The history the law asks, from the cell (pure) -/

section pure
variable [GooseExts]

/-- `z/lease` is kept on `Lz` from a seen state's revision on (its first attachment at or before it). -/
theorem keptZ_of_cell {σF σ : KVState} {ids0 ids : List w64} {ps0 ps : List Nat} {gs0 gs : List w64}
    {d0 d : Nat} (hF : CellOk σF ids0 ps0 gs0 d0) (h : CellOk σ ids ps gs d) (hps : ps0 <+: ps)
    (hrev : σF.rev ≤ σ.rev) (h1 : 1 ≤ ps0.length) (hlive : lzOf ids ∈ σ.leases.ids) :
    leaseKeptIn σ σF.rev (lzOf ids) zK := by
  obtain ⟨r0, hr0⟩ : ∃ r0, ps0[0]? = some r0 := ⟨ps0[0], List.getElem?_eq_getElem (by omega)⟩
  have hle := (hF.2.z_hist r0 hr0).1
  have hz := (h.2.z_hist r0 (getElem?_prefix hps hr0)).2
  have hl1 : 1 ≤ ps.length := by have := hps.length_le; omega
  refine ⟨hrev, fun r h1 h2 => leaseItemsOf_of_leaseOf (hz hlive r (by omega) h2) (h.1.lz_ne (h.1.ps_ids.2.1 hl1))⟩

/-- `a/lease` is kept on `Lu` from a seen state's revision on, before the revocation. -/
theorem keptA_of_cell {σF σ : KVState} {ids0 ids : List w64} {ps0 ps : List Nat} {gs0 gs : List w64}
    {d0 d : Nat} (hF : CellOk σF ids0 ps0 gs0 d0) (h : CellOk σ ids ps gs d) (hps : ps0 <+: ps)
    (hrev : σF.rev ≤ σ.rev) (h2 : 2 ≤ ps0.length) (hd : d = 0) (hlive : luOf ids ∈ σ.leases.ids) :
    leaseKeptIn σ σF.rev (luOf ids) aK := by
  obtain ⟨r1, hr1⟩ : ∃ r1, ps0[1]? = some r1 := ⟨ps0[1], List.getElem?_eq_getElem (by omega)⟩
  have hle := (hF.1.hist r1 hr1).1
  have ha := (h.2.a_hist r1 (getElem?_prefix hps hr1) hd).2
  have hl2 : 2 ≤ ps.length := by have := hps.length_le; omega
  refine ⟨hrev, fun r h1 h2 => leaseItemsOf_of_leaseOf (ha hlive r (by omega) h2) (h.1.lu_ne (h.1.ps_ids.2.2 hl2))⟩

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The law's mask is outside the cell's namespace. -/
theorem lawMask_cell : lessorLawMask ⊆ (⊤ : CoPset) \ ↑cellN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, fun hc => ?_⟩
  unfold lessorLawMask at hp
  simp only [Iris.Std.LawfulSet.mem_union] at hp
  rcases hp with (((h | h) | h) | h) | h <;> exact ndot_ne_disjoint nroot (by decide) p ⟨hc, h⟩

/-- **The lease `id` holds `k` at every index of the lessor `γl` from `m` on**, while the main thread
holds u's revocation unpermitted (the S4 probe's `leaseHoldsFrom`, through the cell). -/
def holdsFrom (γc : CellNames) (γl : GName) (m : Nat) (id : w64) (k : GoString) : IProp GF :=
  iprop(□ ∀ (i : Nat) (σl : lease.LSnap), ⌜m ≤ i⌝ -∗ lease.lessorAt γl i σl -∗
    monoNatAuthOwn γc.a (1 : Qp).half 0 ={⊤}=∗ monoNatAuthOwn γc.a (1 : Qp).half 0 ∗ ⌜lsHolds σl id k⌝)

instance holdsFrom_persistent (γc : CellNames) (γl : GName) (m : Nat) (id : w64) (k : GoString) :
    Persistent (holdsFrom (GF := GF) γc γl m id k) := by
  unfold holdsFrom; infer_instance

/-- **A passed keys verdict over a held lease is impossible** (the S4 probe's `leaseKeysVerdict_refused`,
through the cell): the principal is denied reading `k`. -/
theorem holds_refutes_keys (γc : CellNames) (γl : GName) (m : Nat) (id : w64) (k : GoString)
    (M : auth.AuthMode) (n : Nat) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) :
    holdsFrom (GF := GF) γc γl m id k ∗
      □ (auth.permVerdictFrom M n info k [] .read GoInterface.nil ={⊤}=∗ False) ∗
      leaseKeysVerdictFrom M n info γl m id .read ∗ monoNatAuthOwn γc.a (1 : Qp).half 0 ={⊤}=∗ False := by
  iintro ⟨#Hh, #Hd, Hv, Ham⟩
  iunfold leaseKeysVerdictFrom at Hv
  iunfold holdsFrom at Hh
  icases Hv with (Habs | ⟨%l, Hv⟩)
  · iunfold lease.leaseAbsentFrom at Habs
    icases Habs with ⟨%i, %σ, %hσ, #Ha⟩
    imod Hh $$ %i %σ %hσ.1 Ha Ham with ⟨-, %hh⟩
    obtain ⟨⟨l, hl⟩, -⟩ := hh
    rw [hσ.2] at hl
    cases hl
  · iunfold leaseOfKeysVerdictFrom at Hv
    icases Hv with ⟨%ks, Hks, Hall⟩
    iunfold lease.leaseKeysFrom at Hks
    icases Hks with ⟨%i, %σ, %hσ, #Ha⟩
    imod Hh $$ %i %σ %hσ.1 Ha Ham with ⟨-, %hh⟩
    have hk : k ∈ ks := (hσ.2.2.1 k).2 hh.2
    ihave Hk := BigSepL.bigSepL_mem hk $$ Hall
    iapply Hd $$ Hk

/-- **A passed listing at an index from `m` on lists the held lease**, so its keys verdict is passed. -/
theorem holds_listed (γc : CellNames) (γl : GName) (m i : Nat) (id : w64) (k : GoString) (ids : List w64)
    (hmi : m ≤ i) :
    holdsFrom (GF := GF) γc γl m id k ∗ lease.leaseIdsAt γl i ids ∗
      monoNatAuthOwn γc.a (1 : Qp).half 0 ={⊤}=∗ monoNatAuthOwn γc.a (1 : Qp).half 0 ∗ ⌜id ∈ ids⌝ := by
  iintro ⟨#Hh, #Hids, Ham⟩
  iunfold lease.leaseIdsAt at Hids
  icases Hids with ⟨%σ, %hσ, #Ha⟩
  iunfold holdsFrom at Hh
  imod Hh $$ %i %σ %hmi Ha Ham with ⟨Ham, %hh⟩
  imodintro
  iframe Ham
  ipureintro
  obtain ⟨⟨l, hl⟩, -⟩ := hh
  exact (hσ.2 id).2 (by rw [hl]; rfl)

end defs

end etcd_authlease
end EtcdGrove
end Perennial
