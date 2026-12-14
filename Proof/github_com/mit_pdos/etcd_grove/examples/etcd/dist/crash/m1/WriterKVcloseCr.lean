/- I-L. (2026-12-14, #92) **The normal KV hook close at the compaction writer's link** `crLink`:
`hookClose_writer_unchangedQ` and `closeRestSameQ` (`WriterClosesQ`, `WriterBatchCloseQ`) ported to `crLink`. A KV
entry that does not compact (`hrev`) leaves the revision eighth the link holds at the processed prefix, which moves to
the next prefix. The close advances both last-write halves, the link's (`writeLink`) and the batch lock's
`batchWrites`, which it borrows through the row's accessor (`hTM`, as `writerClusterCr_closeQ`'s). It covers both
outcomes of the write: nothing written (`unbumpWit` with the image unchanged) and the pending write committed
(`bumpWit`). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCompact
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClosesQ

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`closeRestSameQ` at `crLink`**: the revision eighth moved from `A` to `A ++ [m]` (`hrev`; the unbump
alternative excluded once the thread holds its witness again), both last-write halves advanced
(`batchWrites_close`), the server link closed as the writer's (identity or bumped, the claim kept: `hcl`) and the
rest link at the image identity (`hiI`). -/
theorem closeRestSameCrQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hrev : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      ((unbumpWit γw ∗ ⌜kvModel γr.kv (A ++ [m]) = kvModel γr.kv A⌝) ∨ bumpWit γw) -∗
      batchWrites γw γ.ph.q γ.ph.m0.1 -∗ applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗
        (unbumpWit γw ∗ batchWrites γw γ.ph.q γ.ph.m0.1) := by
  have hstep : (iprop(((unbumpWit γw ∗ ⌜kvModel γr.kv (A ++ [m]) = kvModel γr.kv A⌝) ∨ bumpWit γw) ∗
      batchWrites γw γ.ph.q γ.ph.m0.1 ∗ srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))) ∗
      consLk γ (crLink γr γw k0 γil) s ⊢ |==> ((unbumpWit γw ∗ batchWrites γw γ.ph.q γ.ph.m0.1) ∗
        consLk γ (crLink γr γw k0 γil) ⟨s.k,s.k,s.k,false⟩) := by
    iintro ⟨⟨Hu, Hbw, #HP, #HB⟩, HL⟩
    ihave #Hp := HP
    iunfold srvLatePub at Hp
    icases Hp with ⟨%nm, #Hp, -⟩
    ihave #HA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append _ _) $$ HB
    icases revExtract γ γr γw k0 γil s nm A hp (by omega) $$ [$Hp $HA $HL] with ⟨HL, Hw, Hr⟩
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hp $HL] with ⟨HL, Hil⟩
    ihave Hstep : iprop(|==> (unbumpWit γw ∗ consLk γ (srvLink γr.raft.raft γw) ⟨s.k,s.k,s.k,false⟩))
        $$ [Hu HL]
    · icases Hu with (⟨Hu, %hid⟩ | Hbm)
      · iapply lkStep_srvLink_closeId γ γr.raft.raft γw _ s hk
          (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm)
          (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm hcl)
        iframe Hu HP HB HL
      imod (lkStep_srvLink_doneBumped γ γr.raft.raft γw s hk hp _
          (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm hcl)) $$ [Hbm HL] with ⟨⟨Hu, -⟩, HL⟩
      · iframe Hbm HP HB HL
      imodintro; iframe Hu HL
    imod Hstep with ⟨Hu, HL⟩
    icases Hr with (Hcr | ⟨-, Hu'⟩)
    rotate_left
    · iexfalso
      iunfold unbumpWit at Hu Hu'
      icases Hu with ⟨%n, #Hn, Hu⟩
      icases Hu' with ⟨%n', #Hn', Hu'⟩
      iunfold latePub at Hn Hn'
      icombine Hn Hn' gives %heq
      have h := Option.some_inj.mp heq.2
      subst n'
      iapply token_exclusive n.γu $$ Hu Hu'
    have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z s.k := by simp; omega
    ihave #Hreach : ilReach γr (uint.Z s.k) $$ []
    · iunfold ilReach
      iexists (A ++ [m])
      iframe HB
      ipureintro; exact hc.symm
    ihave #Hid : ilIdRow γr k0 (uint.Z s.k) $$ []
    · iunfold ilIdRow
      iintro !> %A' #HA' %ha
      have hl : A'.length = (A ++ [m]).length := by simp; omega
      ihave %he := srvRLogLb_eq_of_len γr A' (A ++ [m]) hl $$ [$HA' $HB]
      ipureintro; rw [he, List.dropLast_concat]; exact hiI
    imod restLink_kv γr k0 γ.ph.ls s hk $$ [$Hid $Hreach $Hil] with Hil
    imod batchWrites_close γw γ.ph.q γ.ph.m0.1 s.eff s.k nm $$ [$Hp $Hbw $Hw] with ⟨Hbw, Hw⟩
    imodintro
    iframe Hu Hbw
    iapply revPut γ γr γw k0 γil ⟨s.k,s.k,s.k,false⟩ nm (A ++ [m]) hc.symm
    iframe Hp HB Hw
    isplitr [Hcr]
    · iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hp $HL $Hil]
    ileft; rw [hrev]; iexact Hcr
  iintro #Hinv #Hp #Hlb Hu Hbw Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (writes_doneRQ (Rw := TRow.triv) γ q s hp _ _ _ hstep) $$ Hinv Ht [Hu Hbw] Hst
  iframe Hu Hbw Hp Hlb

/-- **`hookClose_writer_unchangedQ` at `crLink`**: the same channel split, the batch lock's `batchWrites` borrowed
through the row's accessor `hTM` and returned before the lock is rebuilt. -/
theorem hookClose_cr_unchangedQ (k0 : Nat) (γil : GName) (q : Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF)
    (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    {c : apply.Chain} {rq : apply.IRRModel} {log : mvcc.Log} {lg : Bool} {T : List w64} {X : apply.Outcome → Prop}
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A)
    (hid : apply.closeOk c rq log lg T X log → kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hrev : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A)
    (hTM : ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm)) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      (hookDone γ TM ∗ applyThreadQ γ q { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf γw false ∗
        unbumpWit γw) -∗
      ∃ x : (srvApi.srvChan γ γw).X, (srvApi.srvChan (GF := GF) γ γw).I x ∗
        ((((srvApi.srvChan γ γw).I x ∗ ⌜apply.closeOk c rq log lg T X log⌝) ∨ ∃ pend,
          (srvApi.srvChan γ γw).O pend x ∗ ⌜apply.closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗
        batchLockInv γ TM ∗ (applyThreadQ γ q ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗
          ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf γw false ∗ unbumpWit γw)) := by
  obtain ⟨-, hi, hlt, -, -⟩ := hpre
  have hk : uint.Z ({ st with k := m.index, pending := true } : ApplyState).k =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).p + 1 := by
    dsimp only; rw [hi] at hlt ⊢; word
  have hlen' : uint.Z γr.raft.ai0 + A.length + 1 =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).k := by dsimp only; omega
  iintro #Hinv #Hp #Hlb ⟨Hdone, Hst, Happ, Hrtm, Hbe, Hl, Hu⟩
  iunfold hookDone at Hdone
  icases Hdone with ⟨%mm, Hmt, HTM, #Hreg⟩
  icases hTM mm $$ HTM with ⟨Hbw, Hback⟩
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  iexists ({ st with k := m.index, pending := true } : ApplyState)
  simp only [srvApi.srvChan]
  isplitl [Hst Hu]
  · iframe Hst Hu
  iintro Hc
  ihave Hfin : iprop(|={⊤}=> applyThreadQ γ q ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗
      (unbumpWit γw ∗ batchWrites γw γ.ph.q γ.ph.m0.1))
    $$ [Hc Hcu Hbw]
  · icases Hc with (⟨⟨Hst, -, Hu⟩, %Hok⟩ | ⟨%pend, ⟨Hst, Hw⟩, %Hok⟩)
    · iapply (closeRestSameCrQ q γ _ γr γw E k0 γil A m rfl hk hlen' hiI hcl hrev) $$ Hinv Hp Hlb [Hu] Hbw [Hst Hcu]
      ileft; iframe Hu; ipureintro; exact hid Hok
      iunfold applyThreadQ; iframe Hst Hcu
    icases Hw with (⟨%hpd, Hu⟩ | Hw)
    · subst hpd
      have Hok' : apply.closeOk c rq log lg T X log := by
        simpa only [mvcc.commitLog, ↓reduceIte] using Hok
      iapply (closeRestSameCrQ q γ _ γr γw E k0 γil A m rfl hk hlen' hiI hcl hrev) $$ Hinv Hp Hlb [Hu] Hbw [Hst Hcu]
      ileft; iframe Hu; ipureintro; exact hid Hok'
      iunfold applyThreadQ; iframe Hst Hcu
    iapply (closeRestSameCrQ q γ _ γr γw E k0 γil A m rfl hk hlen' hiI hcl hrev) $$ Hinv Hp Hlb [Hw] Hbw [Hst Hcu]
    iright; iexact Hw
    iunfold applyThreadQ; iframe Hst Hcu
  imod Hfin with ⟨Hst, Htok, Hu, Hbw⟩
  ihave HTM := Hback $$ Hbw
  imodintro
  iframe Happ Hrtm Hbe Hl Hu Hst
  iunfold batchLockInv; iexists mm; iframe; iexact Hreg

/-- `hookClose_cr_unchangedQ` at `applyThreadOpt γ qo`. -/
theorem hookClose_cr_unchangedOpt (k0 : Nat) (γil : GName) (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF)
    (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    {c : apply.Chain} {rq : apply.IRRModel} {log : mvcc.Log} {lg : Bool} {T : List w64} {X : apply.Outcome → Prop}
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A)
    (hid : apply.closeOk c rq log lg T X log → kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hrev : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A)
    (hTM : ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm)) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      (hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf γw false ∗
        unbumpWit γw) -∗
      ∃ x : (srvApi.srvChan γ γw).X, (srvApi.srvChan (GF := GF) γ γw).I x ∗
        ((((srvApi.srvChan γ γw).I x ∗ ⌜apply.closeOk c rq log lg T X log⌝) ∨ ∃ pend,
          (srvApi.srvChan γ γw).O pend x ∗ ⌜apply.closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗
        batchLockInv γ TM ∗ (applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗
          ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf γw false ∗ unbumpWit γw)) := by
  simp only [applyThreadOpt_eq_Q]
  exact hookClose_cr_unchangedQ k0 γil (qo.getD (1 : Qp).half) γ TM γr γw E A m st ci b rt hlen hpre hiI hid hcl hrev hTM

end Perennial.EtcdGrove.etcd_dist.Skel
