/- Lean-first. I-L, I-B. **Test of the lease-primary claim's handoff through the batch lock's real row** (#92 7703052355,
option (A) specialized to `LeasePrimary`): the put while the batch is still pending, the close with the post-put
claim share, and the observer at release. Nothing here is used; it fixes the shape before any shared statement moves.

The parked `⅛` of `π.ck` lives in a claim slot of the link (`lpSlot`, local here): at the claim of a committed prefix
`D` ending at `p`, or, while an entry's writes are pending, at `p + 1`.
* `lp_put_pending`: with `Q`'s row (`hookDone` of `metaTMR`, `pend` withheld, still pending), the thread's `⅜` and the
  slot at `c`, the physical put of the next claim moves all three to `c + 1`; the slot then names the prefix through
  the entry.
* `lp_close`: the close needs only the thread's post-put share at `kvClaim D'` (`D'` through the entry): it fixes the
  slot's value, which is re-keyed at the processed state; the share goes back to the caller.
* `lp_observer_release`: a holder of the released lock (`obsInX` over the real `batchLockInv`/`metaTMR`), with the
  slot at a state with nothing pending (`batchLockInv_ready`), reads the physical claim as `kvClaim D` at `p`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentKey

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The candidate claim slot of the link at the state `s` (test-local). -/
def lpSlot (π : ApplyPhys) (γr : ReadNames) (s : ApplyState) : IProp GF :=
  iprop(∃ (D : List EntryModel) (v : w64), srvRLogLb γr.raft D ∗
    dghostVar π.ck (DFrac.own (1 : Qp).half.half.half) v ∗
    ⌜v = kvClaim γr.kv D ∧ (uint.Z γr.raft.ai0 + D.length = uint.Z s.p ∨
      (s.pending = true ∧ uint.Z γr.raft.ai0 + D.length = uint.Z s.p + 1))⌝)

/-- The physical put of the next claim, under `Q`'s row with `pend` withheld: the row's `½`, the thread's `⅜` and the
slot's `⅛` move to `c + 1`. The put's own effect on the row (`hput`, the claim key put's hook keys, as
`ApplyLeasePrimary`'s `UnsafePut`) and its meta facts are inputs. -/
theorem lp_put_pending (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams)
    (hP : ciKeys P) (Ir : IProp GF) (Q : w64 → IProp GF) (b : Loc) (st st1 : BSess)
    (γr : ReadNames) (s : ApplyState) (hpd : s.pending = true) (c : w64)
    (D' : List EntryModel) (hD' : kvClaim γr.kv D' = c + W64 1)
    (hlen : uint.Z γr.raft.ai0 + D'.length = uint.Z s.p + 1)
    (hc1 : claimOfP P st1.S = c + W64 1)
    (hm : ∀ m, metaIs st.S m → metaIs st1.S m)
    (hrt : metaRaftTermOf st1.S = metaRaftTermOf st.S)
    (hput : batchLocked (GF := GF) γB P b st ∗ hkOwn γB (hkData P st.S) ⊢
      batchLocked γB P b st1 ∗ hkOwn γB (hkData P st1.S)) :
    hookDone (γ.withPh π) (metaTMR cl π γB P Ir Q) ∗ batchLocked γB P b st ∗
      dghostVar π.ck (DFrac.own apply.claimFrac38) c ∗ lpSlot π γr s ∗ srvRLogLb γr.raft D' ==∗
    hookDone (γ.withPh π) (metaTMR cl π γB P Ir Q) ∗ batchLocked γB P b st1 ∗
      dghostVar π.ck (DFrac.own apply.claimFrac38) (c + W64 1) ∗ lpSlot π γr s := by
  iintro ⟨Hd, Hl, H38, Hs, #HD'⟩
  iunfold hookDone at Hd
  icases Hd with ⟨%mm, Hmt, HTM, Hreg, Hterm⟩
  icases metaTMR_agree cl π γB hP b st mm Ir Q $$ [$Hl $HTM] with ⟨Hl, Hhk, %Hmm, Hck, #Hrk, HIr, HQ⟩
  iunfold lpSlot at Hs
  icases Hs with ⟨%D, %v, #HD, H18, %hv⟩
  iunfold metaCk at Hck
  ihave %e1 := dghostVar_agree _ _ _ _ _ $$ H38 H18
  subst e1
  icombine H38 H18 as Hhalf
  rw [apply.claimFrac_sum]
  imod dghostVar_update_halves (c + W64 1) _ _ _ $$ Hck Hhalf with ⟨Hck, Hhalf⟩
  ihave ⟨H38, H18⟩ := dghostVar_split π.ck (c + W64 1) (DFrac.own apply.claimFrac38)
      (DFrac.own (1 : Qp).half.half.half) $$ [Hhalf]
  · rw [DFrac.op_own, apply.claimFrac_sum]; iexact Hhalf
  icases hput $$ [$Hl $Hhk] with ⟨Hl, Hhk⟩
  imodintro
  iframe Hl H38
  isplitl [Hmt Hhk Hck HIr HQ Hreg Hterm]
  · iunfold hookDone
    iexists mm
    iframe Hmt Hreg Hterm
    rw [metaTMR_unfold]
    iframe HIr HQ
    iexists st1.S
    iframe Hhk
    isplitr
    · ipureintro; exact hm mm Hmm
    iunfold metaCk; rw [hc1]; iframe Hck
    rw [hrt]; iexact Hrk
  iunfold lpSlot
  iexists D', (c + W64 1)
  iframe HD' H18
  ipureintro
  exact ⟨hD'.symm, Or.inr ⟨hpd, hlen⟩⟩

/-- The close at the processed state `s'` (`p' = p + 1`, nothing pending), from the slot at the pending `s` and the
thread's post-put share at `kvClaim D'`; the share goes back. Whether or not the entry changed the claim, the share's
value is the evidence. -/
theorem lp_close (π : ApplyPhys) (γr : ReadNames) (s s' : ApplyState) (q : Qp) (D' : List EntryModel)
    (hlen : uint.Z γr.raft.ai0 + D'.length = uint.Z s'.p) :
    lpSlot π γr s ∗ dghostVar π.ck (DFrac.own q) (kvClaim γr.kv D') ∗ srvRLogLb γr.raft D' ⊢
      lpSlot π γr s' ∗ dghostVar π.ck (DFrac.own q) (kvClaim γr.kv D') := by
  iintro ⟨Hs, Hq, #HD'⟩
  iunfold lpSlot at Hs
  icases Hs with ⟨%D, %v, #HD, H18, %hv⟩
  ihave %e := dghostVar_agree _ _ _ _ _ $$ Hq H18
  iframe Hq
  iunfold lpSlot
  iexists D', v
  iframe HD' H18
  ipureintro
  exact ⟨e.symm, Or.inl hlen⟩

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The observer at release: under the released lock's real row and the slot at a state with nothing pending, the
physical claim is the claim of the committed prefix ending at `p`. -/
theorem lp_observer_release (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (hP : ciKeys bk.P) (Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData)
    (γr : ReadNames) (s : ApplyState) (hpd : s.pending = false) :
    obsInX bk.γB bk.P (mvccW bk.gx) (batchLockInv (γ.withPh π) (metaTMR cl π bk.γB bk.P Ir Q)) S X ∗
      lpSlot π γr s ⊢
    obsInX bk.γB bk.P (mvccW bk.gx) (batchLockInv (γ.withPh π) (metaTMR cl π bk.γB bk.P Ir Q)) S X ∗
      lpSlot π γr s ∗ ∃ D : List EntryModel, srvRLogLb γr.raft D ∗
        ⌜uint.Z γr.raft.ai0 + D.length = uint.Z s.p ∧
          claimNum (backend.dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
            go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim γr.kv D⌝ := by
  iintro ⟨Ho, Hs⟩
  iunfold lpSlot at Hs
  icases Hs with ⟨%D, %v, #HD, H18, %hv⟩
  ihave ⟨Ho, H18, %hm⟩ := obsInX_metaClaim cl γ π bk hP Ir Q S X v (1 : Qp).half.half.half $$ [Ho H18]
  · iframe Ho H18
  have hl : uint.Z γr.raft.ai0 + D.length = uint.Z s.p := by
    rcases hv.2 with h | ⟨h, _⟩
    · exact h
    · rw [hpd] at h; cases h
  iframe Ho
  isplitl [H18]
  · iunfold lpSlot; iexists D, v; iframe HD H18; ipureintro; exact hv
  iexists D
  iframe HD
  ipureintro
  exact ⟨hl, hm.2.1.trans hv.1⟩

#print axioms lp_put_pending
#print axioms lp_close
#print axioms lp_observer_release
end Perennial.EtcdGrove.etcd_dist.Skel
