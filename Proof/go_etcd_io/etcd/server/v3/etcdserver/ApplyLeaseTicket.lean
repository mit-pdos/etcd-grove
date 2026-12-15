/- A live claim borrows the install ticket only at an active entry.
The index follows the ghost log, including through a replay window.
At none the statements reduce to the ordinary apply specifications. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__apply
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyEntries

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]


structure ApplyLeaseTicket (GF : BundledGFunctors) where
  own : Loc → ApplyNames → apply.AEnv GF → ReadNames → w64 → IProp GF
  mono : ∀ s γ E γr a b, uint.Z a ≤ uint.Z b → own s γ E γr a ⊢ own s γ E γr b

/-- The ticket is indexed by the ghost applied index, independently of the token cursor. -/
def applyRights (tk : Option (ApplyLeaseTicket GF)) (s : Loc) (γ : ApplyNames) (E : apply.AEnv GF)
    (γr : ReadNames) (idx ci : w64) : IProp GF :=
  match tk with
  | none => srvTokRights γr.raft E ci
  | some t => iprop(srvTokRights γr.raft E ci ∗ t.own s γ E γr idx)

theorem applyRights_mono (tk : Option (ApplyLeaseTicket GF)) (s : Loc) (γ : ApplyNames) (E : apply.AEnv GF)
    (γr : ReadNames) (idx idx' ci ci' : w64) (hi : uint.Z idx ≤ uint.Z idx') (hc : uint.Z ci ≤ uint.Z ci') :
    applyRights tk s γ E γr idx ci ⊢ applyRights tk s γ E γr idx' ci' := by
  cases tk with
  | none => exact srvTokRights_mono γr.raft E ci ci' hc
  | some t =>
    simp only [applyRights]
    iintro ⟨Hr, Ht⟩
    isplitl [Hr]
    · iapply srvTokRights_mono γr.raft E ci ci' hc $$ Hr
    iapply t.mono s γ E γr idx idx' hi $$ Ht

abbrev EtcdServer.apply.specTicketAt (tk : Option (ApplyLeaseTicket GF)) (P : auth.AuthMode → Prop)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl) : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (b : GoInterface) (es : GoSlice) (ents : List Loc) (ms : List EntryModel) (f0 : w64) (ep : Loc) (cs : Loc)
    (rac : GoChan) (st : ApplyState) (a at0 : w64) (x : apply.ApplyKV) (γr : ReadNames) (k0 : Nat)
    (kv : Nat) (rp : RestartPt) (A : List EntryModel) (γp : WTNames) (dv : Option NodeH) (w : Nat) (g : w64)
    (sa : auth.AuthState) (rt : w64),
  P E.authMode → receiptBound GF ≤ 2 ^ 48 →
  ms ≠ [] → entriesFrom f0 ms → loopOk γ st (f0 - 1) →
  uint.Z (f0 - 1) ≤ uint.Z (ciEff γ st.k) → logShapeM E.lm ms →
  logPutsOk ms →
  dvOk ρ.raft γr.kv.c0 dv (ciEff γ st.k) (g + 1) ms →
  rt ≠ W64 0 →
  srvBeTie E b →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ciRaftTerm γ.ci rt ∗
      isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls)
        (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) ∗ batchWaitOk ρ E ms ∗
      es ↦*□ ents ∗ entriesAt ents ms ∗
      applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciApplying ci a at0 ∗ epConfState ep cs ∗
      epCsAt ρ.raft kv (ghostOf rp A) cs ∗
      srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvApplyKVM s E ρ.wait γ ρ.lw x sa (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗ srvAppliedOwn γr g ∗
      appliedLogAt γr g x.log ∗ batchCommittedIdx γr ms ∗ srvWTPool E γp ∗
      srvWTTaken γp.cnt w ∗ srvFS s ∗
      kvAppliedM γr.raft γr.kv (ghostOf rp A) x sa ∗ srvRestRM E γr k0 rp A ∗
      kvBatchR γr (ciEff γ st.k) (f0 - 1) rp A ms ∗
      ⌜uint.Z g = uint.Z γr.raft.ai0 + (ghostOf rp A).length⌝ ∗
      dvView ρ.raft kv dv (ghostOf rp A) ∗ dvRes s ρ.raft dv (A ++ ms) ∗
      (EtcdServer.apply.specAt.match_1 (fun _ => IProp GF) dv (fun _ => iprop(True)) (fun n => letI := srvStor (GF := GF) ρ.raft.raft; nodeRunning n ρ.raft.raft.cl srvClusterN (1 : Qp).half)) ∗
      srvApRes s γr k0 (ghostOf rp A) ∗
      applyRights tk s γ E γr g (ciEff γ st.k) ∗
      ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st rt ∗
      ciTripSup (Tripc γr.raft.raft.cl) γr.raft.raft.cl rt ms }}
    (App (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"apply"))
      (Val #es)) (Val #ep)) (Val #rac))
  {{ (appliedt appliedi : w64) (shouldStop : Bool),
      RET (PairV (PairV #appliedt #appliedi) #shouldStop);
        srvFS s ∗ ciRaftTerm γ.ci rt ∗ dvView ρ.raft kv dv (ghostOf rp (A ++ ms)) ∗
        (EtcdServer.apply.specAt.match_1 (fun _ => IProp GF) dv (fun _ => iprop(True)) (fun n => letI := srvStor (GF := GF) ρ.raft.raft; nodeRunning n ρ.raft.raft.cl srvClusterN (1 : Qp).half)) ∗
        srvApRes s γr k0 (ghostOf rp (A ++ ms)) ∗
        (∃ (st' : ApplyState) (a' at' : w64) (csl : Loc) (g' : w64),
          applyThreadOpt γ qo st' ∗ applyRights tk s γ E γr g' (ciEff γ st'.k) ∗ applyBackend γ ci b ∗
          ciApplying ci a' at' ∗
          epConfState ep csl ∗ epCsAt ρ.raft kv (ghostOf rp (A ++ ms)) csl ∗ srvLgReader s ∗
          srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvAppliedOwn γr g' ∗
          srvWTTaken γp.cnt (w + ms.length) ∗
          (∃ (x' : apply.ApplyKV) (sa' : auth.AuthState), srvApplyKVM s E ρ.wait γ ρ.lw x' sa' (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗
            ⌜entriesStep (ciEff γ st.k) (srvClaimsM γr A) ms x x'⌝ ∗ appliedLogAt γr g' x'.log ∗
            kvAppliedM γr.raft γr.kv (ghostOf rp (A ++ ms)) x' sa' ∗
            srvRestRM E γr k0 rp (A ++ ms)) ∗ ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st' rt ∗
          ⌜uint.Z g' = uint.Z γr.raft.ai0 + (ghostOf rp (A ++ ms)).length ∧
            (ms.getLast?).map EntryModel.index = some appliedi ∧
            (ms.getLast?).map EntryModel.term = some appliedt ∧
            loopOk γ st' appliedi ∧
            uint.Z (ciEff γ st'.k) = max (uint.Z (ciEff γ st.k)) (uint.Z appliedi) ∧
            shouldStop = false⌝) }}

abbrev EtcdServer.apply.specTicket (tk : Option (ApplyLeaseTicket GF))
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl) : Prop :=
  EtcdServer.apply.specTicketAt (GF := GF) (hG := hG) tk (· ≠ .any) links prs qo CIPc Tripc HkS (TMsc := TMsc) (Chan := Chan) (TMsch := TMsch)

abbrev EtcdServer.applyEntries.specBatchTicketAt (tk : Option (ApplyLeaseTicket GF)) (P : auth.AuthMode → Prop)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl) : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (b : GoInterface) (ep ap : Loc) (es : GoSlice) (ents : List Loc) (ms : List EntryModel) (f0 : w64)
    (rac : GoChan) (st : ApplyState) (ai at0 a t : w64) (cs : Loc)
    (x : apply.ApplyKV) (γr : ReadNames) (k0 : Nat)
    (kv : Nat) (rp : RestartPt) (A : List EntryModel) (γp : WTNames)
    (dv : Option NodeH) (w : Nat) (g : w64) (sa : auth.AuthState) (rt : w64),
  P E.authMode → receiptBound GF ≤ 2 ^ 48 →
  (ms = [] ∨ (entriesFrom f0 ms ∧ uint.Z f0 ≤ uint.Z ai + 1)) → uint.Z ai + 1 < 2 ^ 64 →
  loopOk γ st ai → uint.Z ai ≤ uint.Z (ciEff γ st.k) → logShapeM E.lm (unapplied ai ms) → logPutsOk (unapplied ai ms) →
  dvOk ρ.raft γr.kv.c0 dv (ciEff γ st.k) (g + 1) (unapplied ai ms) →
  uint.Z g = uint.Z γr.raft.ai0 + (ghostOf rp A).length →
  (unapplied ai ms = [] ∨ rt ≠ W64 0) →
  srvBeTie E b →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ciRaftTerm γ.ci rt ∗
      isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls)
        (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) ∗ batchWaitOk ρ E ms ∗
      taEntriesAddr ap ↦□ es ∗ taRaftAdvancedCAddr ap ↦□ rac ∗ es ↦*□ ents ∗ entriesAt ents ms ∗
      epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epConfState ep cs ∗
      epCsAt ρ.raft kv (ghostOf rp A) cs ∗
      applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciApplying ci a t ∗ srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗
      srvApplyKVM s E ρ.wait γ ρ.lw x sa (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗ srvAppliedOwn γr g ∗ appliedLogAt γr g x.log ∗
      batchCommittedIdx γr ms ∗ srvWTPool E γp ∗ srvWTTaken γp.cnt w ∗ srvFS s ∗
      kvAppliedM γr.raft γr.kv (ghostOf rp A) x sa ∗ srvRestRM E γr k0 rp A ∗
      kvBatchR γr (ciEff γ st.k) ai rp A (unapplied ai ms) ∗
      dvView ρ.raft kv dv (ghostOf rp A) ∗ dvRes s ρ.raft dv (A ++ unapplied ai ms) ∗ (EtcdServer.applyEntries.specBatchAt.match_1 (fun _ => IProp GF) dv (fun _ => iprop(True)) (fun n => letI := srvStor (GF := GF) ρ.raft.raft; nodeRunning n ρ.raft.raft.cl srvClusterN (1 : Qp).half)) ∗
      srvApRes s γr k0 (ghostOf rp A) ∗ applyRights tk s γ E γr g (ciEff γ st.k) ∗
      ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st rt ∗
      ciTripSup (Tripc γr.raft.raft.cl) γr.raft.raft.cl rt (unapplied ai ms) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyEntries"))
      (Val #ep)) (Val #ap))
  {{ RET #(); srvFS s ∗ ciRaftTerm γ.ci rt ∗ dvView ρ.raft kv dv (ghostOf rp (A ++ unapplied ai ms)) ∗ (EtcdServer.applyEntries.specBatchAt.match_1 (fun _ => IProp GF) dv (fun _ => iprop(True)) (fun n => letI := srvStor (GF := GF) ρ.raft.raft; nodeRunning n ρ.raft.raft.cl srvClusterN (1 : Qp).half)) ∗
      srvApRes s γr k0 (ghostOf rp (A ++ unapplied ai ms)) ∗
      ∃ (st' : ApplyState) (ai' at' a' t' : w64) (cs' : Loc) (g' : w64),
        epAppliedIAddr ep ↦ ai' ∗ epAppliedTAddr ep ↦ at' ∗ epConfState ep cs' ∗
        epCsAt ρ.raft kv (ghostOf rp (A ++ unapplied ai ms)) cs' ∗
        applyThreadOpt γ qo st' ∗ applyRights tk s γ E γr g' (ciEff γ st'.k) ∗ applyBackend γ ci b ∗
        ciApplying ci a' t' ∗ srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗
        srvAppliedOwn γr g' ∗ srvWTTaken γp.cnt (w + (unapplied ai ms).length) ∗
        (∃ (x' : apply.ApplyKV) (sa' : auth.AuthState), srvApplyKVM s E ρ.wait γ ρ.lw x' sa' (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗
          ⌜entriesStep (ciEff γ st.k) (srvClaimsM γr A) (unapplied ai ms) x x'⌝ ∗ appliedLogAt γr g' x'.log ∗
          kvAppliedM γr.raft γr.kv (ghostOf rp (A ++ unapplied ai ms)) x' sa' ∗
          srvRestRM E γr k0 rp (A ++ unapplied ai ms)) ∗ ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st' rt ∗
        ⌜uint.Z g' = uint.Z γr.raft.ai0 + (ghostOf rp (A ++ unapplied ai ms)).length ∧
          loopOk γ st' ai' ∧
          uint.Z ai' = max (uint.Z ai) (((ms.getLast?).map (fun m => uint.Z m.index)).getD 0) ∧
          uint.Z ai' = uint.Z ai + (unapplied ai ms).length ∧
          ((unapplied ai ms = [] ∧ ciEff γ st'.k = ciEff γ st.k) ∨
            uint.Z (ciEff γ st'.k) = max (uint.Z (ciEff γ st.k)) (uint.Z ai')) ∧
          termAfter at0 (unapplied ai ms) at'⌝ }}

abbrev EtcdServer.applyEntries.specBatchTicket (tk : Option (ApplyLeaseTicket GF))
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl) : Prop :=
  EtcdServer.applyEntries.specBatchTicketAt (GF := GF) (hG := hG) tk (· ≠ .any) links prs qo CIPc Tripc HkS (TMsc := TMsc) (Chan := Chan) (TMsch := TMsch)

end spec
end EtcdGrove
end Perennial
