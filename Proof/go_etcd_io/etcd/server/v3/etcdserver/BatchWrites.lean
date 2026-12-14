/- I-L. The last real write of each backend generation.

The opening thread allocates both halves at the opening index. The batch owns one
throughout. The server puts the other in the live link on publication or snapshot
replacement. Only a writer holding both can advance the index. A save temporarily
records that the index written by UnsafeSave covers this write. Later updates to
the cached index for skipped entries leave both halves alone. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
  [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Encode the fresh cell name in the lock counter name q. The second coordinate
gives infinitely many choices, so the counter itself is still fresh. futPhys keeps q. -/
def lastWritePair (q : GName) : GName × Nat :=
  (Pos.Countable.decode (Pos.ofNat q)).getD (0, 0)

private theorem lastWritePair_infinite (g : GName) : PredInfinite (fun q => (lastWritePair q).1 = g) := by
  intro xs
  obtain ⟨n, hn, _⟩ := pred_infinite_not_mem (xs.map fun x => (lastWritePair x).2) []
  let p := Pos.Countable.encode (g, n)
  have hp : Pos.ofNat (p.toNat - 1) = p := by
    apply Pos.Pos_toNat_inj
    rw [Pos.toNat_ofNat]
    have := Pos.Pos_toNat_pos p
    omega
  have he : lastWritePair (p.toNat - 1) = (g, n) := by
    unfold lastWritePair
    rw [hp]
    simp only [p, Pos.Countable.decode_encode, Option.getD_some]
  refine ⟨p.toNat - 1, congrArg Prod.fst he, fun hm => hn ?_⟩
  exact List.mem_map.mpr ⟨_, hm, congrArg Prod.snd he⟩

def lastWriteHalf (q : GName) (e : w64) : IProp GF :=
  ghostVar (lastWritePair q).1 (1 : Qp).half e

private theorem lockWritePair_alloc (a : w64) :
    ⊢ |==> ∃ q : GName, srvLockQ (GF := GF) q a ∗ monoNatLbOwn q (uint.nat a) ∗
      lastWriteHalf q a ∗ lastWriteHalf q a := by
  iintro
  imod ghostVar_alloc (GF := GF) a with ⟨%g,Hg⟩
  imod mono_nat_own_alloc_strong (GF := GF) _ (uint.nat a) (lastWritePair_infinite g)
    with ⟨%q, %hq, Hq, #Hlb⟩
  icases ghostVar_halves g a $$ Hg with ⟨Ha,Hb⟩
  imodintro; iexists q
  unfold lastWriteHalf srvLockQ
  rw [hq]
  iframe Hq Hlb Ha Hb

/-- During bootstrap no write can require a prefix beyond the opening index.
The first later write carries the evidence that the live link was published. -/
def batchWrites (lw q : GName) (a : w64) : IProp GF :=
  iprop(∃ e : w64, lastWriteHalf q e ∗ (⌜uint.Z e ≤ uint.Z a⌝ ∨ ∃ nm : SrvLate, latePub lw nm))

/-- Between the save and bbolt commit, the saved index m covers the same e. -/
def savedWrites (lw q : GName) (a m : w64) : IProp GF :=
  iprop(∃ e : w64, lastWriteHalf q e ∗ (⌜uint.Z e ≤ uint.Z a⌝ ∨ ∃ nm : SrvLate, latePub lw nm) ∗
    ⌜uint.Z e ≤ uint.Z m⌝)

instance batchWrites_timeless (lw q : GName) (a : w64) :
    Timeless (batchWrites (GF := GF) lw q a) := by
  unfold batchWrites lastWriteHalf; infer_instance

instance savedWrites_timeless (lw q : GName) (a m : w64) :
    Timeless (savedWrites (GF := GF) lw q a m) := by
  unfold savedWrites lastWriteHalf; infer_instance

def writeLink (L : TLink GF) : TLink GF :=
  ⟨L.B, fun π s => iprop(L.IL π s ∗ lastWriteHalf π.q s.eff),
    by infer_instance, fun _ _ => by unfold lastWriteHalf; infer_instance⟩

theorem batchWrites_alloc (lw : GName) (a : w64) :
    ⊢ |==> ∃ q : GName, srvLockQ (GF := GF) q a ∗ monoNatLbOwn q (uint.nat a) ∗
      batchWrites lw q a ∗ lastWriteHalf q a := by
  iintro
  imod lockWritePair_alloc (GF := GF) a with ⟨%q,Hq,#Hlb,Ha,Hb⟩
  imodintro; iexists q; iframe Hq Hlb Hb
  iunfold batchWrites; iexists a; iframe Ha
  ileft; ipureintro; exact Int.le_refl _

theorem savedWrites_release (lw q : GName) (a m : w64) :
    savedWrites (GF := GF) lw q a m ⊢ batchWrites lw q a := by
  unfold savedWrites batchWrites
  iintro ⟨%e,He,Hg,-⟩; iexists e; iframe He Hg

theorem batchWrites_close (lw q : GName) (a e e' : w64) (nm : SrvLate) :
    latePub (GF := GF) lw nm ∗ batchWrites lw q a ∗ lastWriteHalf q e ⊢
    |==> (batchWrites lw q a ∗ lastWriteHalf q e') := by
  unfold batchWrites lastWriteHalf
  iintro ⟨#Hn,⟨%v,Hv,-⟩,Hs⟩
  imod ghostVar_update_halves e' (lastWritePair q).1 v e $$ Hv Hs with ⟨Hv,Hs⟩
  imodintro
  isplitr [Hs]
  · iexists e'; iframe Hv; iright; iexists nm; iexact Hn
  · iexact Hs

theorem savedWrites_read (lw q : GName) (a m e : w64) :
    savedWrites (GF := GF) lw q a m ∗ lastWriteHalf q e ⊢
      savedWrites lw q a m ∗ lastWriteHalf q e ∗ ⌜uint.Z e ≤ uint.Z m⌝ := by
  unfold savedWrites lastWriteHalf
  iintro ⟨⟨%v,Hv,HG,%h⟩,He⟩
  icombine Hv He gives %ha
  have he := ha.2
  subst v
  isplitr [He]
  · iexists e; iframe Hv HG; ipureintro; exact h
  iframe He; ipureintro; exact h

/-- The incoming half at publication and swap belongs to the new physical backend.
A later Restore at that backend can keep the same half. -/
theorem writeLink_install (γ : ApplyNames) (γs : SrvRaft) (lw : GName) (s : ApplyState) (nm : SrvLate) :
    latePub (GF := GF) lw nm ∗ consLk γ (srvLink γs lw) s ∗ lastWriteHalf γ.ph.q s.eff ⊢
      consLk γ (writeLink (srvLink γs lw)) s := by
  iintro ⟨#Hn, HL, Hs⟩
  iunfold consLk at HL
  icases HL with (⟨HB,-⟩ | ⟨#He,HI⟩)
  · iexfalso; iapply srvLink_B_pub γs lw nm $$ [$Hn $HB]
  iunfold consLk; iright; isimp only [writeLink]; iframe He HI Hs

theorem writeLink_take (γ : ApplyNames) (γs : SrvRaft) (lw : GName) (s : ApplyState) (nm : SrvLate) :
    latePub (GF := GF) lw nm ∗ consLk γ (writeLink (srvLink γs lw)) s ⊢
      consLk γ (srvLink γs lw) s ∗ lastWriteHalf γ.ph.q s.eff := by
  iintro ⟨#Hn, HL⟩
  iunfold consLk at HL
  isimp only [writeLink] at HL
  icases HL with (⟨HB,-⟩ | ⟨#He,HI,Hs⟩)
  · iexfalso; iapply srvLink_B_pub γs lw nm $$ [$Hn $HB]
  iframe Hs; iunfold consLk; iright; iframe He HI

/-- Snapshot replacement installs the incoming half at the image index.
The retired lock keeps its own half for any further retired saves. -/
theorem writeLink_swap [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (γ : ApplyNames) (γs : SrvRaft) (lw : GName) (π : ApplyPhys)
    (s s' : ApplyState) (hpd : s'.pending = false) (he : s'.eff = s'.p) (hp : s'.p = π.m0.1) :
    let L := writeLink (srvLink (GF := GF) γs lw)
    lendHalf lw false ∗ unbumpWit lw ∗ lastWriteHalf π.q π.m0.1 ∗ consLk γ L s ⊢
      |==> (unbumpWit lw ∗ consLk (γ.withPh π) L s' ∗ ∃ (nm : SrvLate) (v : mvcc.Log × Option (List mvcc.Change)),
        ghostVar nm.γs.st (1 : Qp).half.half.half v ∗ lentOut lw nm (uint.nat s.p) ∗
        -- (2026-12-14, #92 7705547907) the old generation's claim slot
        lpSlotN γs nm γ.ph s) := by
  intro L
  iintro ⟨Hh, Hu, Hin, HL⟩
  iunfold lendHalf at Hh
  icases Hh with ⟨%nm, #Hpub, Hh⟩
  icases writeLink_take γ γs lw s nm $$ [$Hpub $HL] with ⟨HL,-⟩
  imod srvLink_lendCore γ γs lw π s s' hpd $$ [Hh Hu HL] with ⟨Hu,HL,Hout⟩
  · iframe Hu HL; iunfold lendHalf; iexists nm; iframe Hpub Hh
  imodintro; iframe Hu Hout
  iapply writeLink_install (γ.withPh π) γs lw s' nm
  iframe Hpub HL
  rw [he, hp]; iexact Hin

end Perennial.EtcdGrove
