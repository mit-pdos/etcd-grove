/-
**`ReadAll` at a hard stop** (F12 (D1), `WAL.ReadAll.spec`'s `hard`, coordinator-E #84 7589013315): what the
reader of the files `ReadAll` decodes does when the registered layout's tail is a hard stop (`TailHard`, the
handle's `HardHandle`, from the `walDecStopI` witness at registration, `walTailsRes_hardIf`): it reads only records
of known types (no `Type`-0 record: the last file's reader from `wr` meets none, `HardRd`'s `¬ TornAt`, so the
`Y` of `walReadFiles_running_end` is empty), and it stops neither at the end nor at a stop `errors.Is` takes for
`io.ErrUnexpectedEOF` (the last file's stop, `HardRd`). So `ReadAll`'s `default` arm is not reached, its loop
does not end at `io.EOF`, and the decoder's error is not `io.ErrUnexpectedEOF` (`decUeS`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllEnd
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Inv
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedSoft
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllLoopP
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DecTerm
public import Proof.errors.ErrTree

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

section hard
variable [GooseExts]

/-- **The files' reader at a hard-stop layout** (see the file header). -/
theorem readAll_hard {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (kk : Nat) (hkk : kk < lay.segs.length)
    (hT : TailHard C Mr d lay) (hH : HardHandle C Mr d lay) :
    (∀ y ∈ (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).recs, WalTypKnown y.typ) ∧
    (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).stop ≠ .eof ∧
    (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).stop.unexpectedEOF = false := by
  obtain ⟨es, -, Y, hY0, hrec, -, -, -, -, hlast⟩ := walReadFiles_running_end hC hab hex hwr kk hkk
  obtain ⟨g, hg⟩ : ∃ g, lay.segs.getLast? = some g := by
    cases h : lay.segs.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hab.nonempty
    | some g => exact ⟨g, rfl⟩
  have hHg := hH g hg
  rw [hT.1, ← hwr] at hHg
  obtain ⟨hlr, hls⟩ := hlast g hg
  obtain ⟨hnT, hne, hnu⟩ := hHg
  have hY : Y = [] := by
    cases Y with
    | nil => rfl
    | cons y Y' =>
      exact absurd ⟨y, by rw [show List.map (fun x => x.fst) g.bs = segImg g from rfl, hlr]; simp, hY0 y rfl⟩ hnT
  subst hY
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [hrec, List.append_nil] at hy
    apply segsPend_typ Mr d.metadata (segsOf (histM d) lay.cuts)
      (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) es
    rcases List.mem_append.1 hy with h | h
    · exact List.mem_append_left _ (List.mem_of_mem_drop h)
    · exact List.mem_append_right _ h
  · rw [← hls]; exact hne
  · rw [← hls]; exact hnu

end hard

section err
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [bufio_sem : _root_.Perennial.bufio.Assumptions]
variable [errs_sem : _root_.Perennial.errors.Assumptions]

open Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- **The loop's decoder error at a reader that ends at a hard stop is not `io.ErrUnexpectedEOF`**
(`errIsNot`; F12 (D1)): the reader's stop (`hL.stop`) is neither the end nor a stop `errors.Is` takes for
`io.ErrUnexpectedEOF`, so `decUeS` gives the error's tree without `ueof` at a stop (`Decode`'s own or a
`decodeRecord` failure's, `rdRest_goFail`); an I/O error is not `ueof` (`isEofOk`) and `errors.Is` answers `false`
on it (`notUeof`). -/
theorem readAll_decErrNot (C : WalCodec) (dec rp : Loc) (IoE : GoInterface → Prop) (eof ueof e : GoInterface)
    (fsD : List (DecFile GF)) (off : Nat) (c : w32) {U : WalUnmarshal} {s : w64 × w64} {fs0 : List (List w8)}
    {accA accP : List WalRec} {pend : List EntryM} {st : RAState} {ix : w64 × w64} {pOff : Nat} {pC : w32}
    (hL : RdLoopP C U s fs0 accA accP pend (fsD.map (·.bs)) off c st ix pOff pC) (hne : e ≠ GoInterface.nil)
    (hst : (rdRest C fs0 0 0#32).stop ≠ .eof) (hsu : (rdRest C fs0 0 0#32).stop.unexpectedEOF = false) :
    decEnv (GF := GF) IoE eof ueof ∗ decPostB C dec rp IoE eof ueof fsD off c e ⊢ errIsNot e ueof := by
  iintro ⟨#Henv, Hpb⟩
  ihave %hp := decEnv_ueof_ptr IoE eof ueof $$ Henv
  ihave #HenvI := Henv
  iunfold decEnv at HenvI
  icases HenvI with ⟨#Hio, -⟩
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  iunfold decPostB at Hpb
  icases Hpb with (⟨%k, -, Hm⟩ | ⟨%hio, #Hnu, -⟩ | ⟨%k, %sx, %off', %c', ⟨%hgf, %hse⟩, #HuS, -⟩)
  · generalize hgd : goDecode C (fsD.map (·.bs)) off c = gd
    rcases gd with ⟨r, fs', off', c'⟩ | ⟨sx, fs', off', c'⟩
    · icases Hm with ⟨%hok, -⟩
      exact absurd hok.1 hne
    · icases Hm with ⟨%hok, #HuS, -⟩
      have hs : (rdRest C fs0 0 0#32).stop = sx := (rdLoopP_stop hL hgd).2
      rw [hs] at hst hsu
      ihave #Htr := decUeS_not_elim ueof e sx hsu hst $$ HuS
      iapply errIsNot_of_tree e ueof hp $$ Herrs Htr
  · ihave #HenvE := Henv
    iunfold decEnv at HenvE
    icases HenvE with ⟨-, -, -, -, -, -, -, #Hise, -⟩
    iunfold isEofOk at Hise
    icases Hise with ⟨%heprops, -⟩
    have hu : ¬ IoE ueof := heprops.2.2
    unfold errIsNot
    isplitr
    · ipureintro; intro h; subst h; exact hu hio
    iunfold notUeof at Hnu
    icases Hnu with ⟨#Hq, -⟩
    ihave #Hu : globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ ueof $$ []
    · iunfold decEnv at Henv
      icases Henv with ⟨-, -, -, -, -, -, #Hueof, -⟩
      iexact Hueof
    ihave #Hq := Hq $$ %ueof Hu
    iintro !> %Φ
    iintro !> - HΦ
    wp_apply Hq as %b %hb
    subst hb
    iapply HΦ
    ipureintro; trivial
  · have hs : (rdRest C fs0 0 0#32).stop = sx := by rw [hL.stop, (rdRest_goFail hgf).2]
    rw [hs] at hst hsu
    ihave #Htr := decUeS_not_elim ueof e sx hsu hst $$ HuS
    iapply errIsNot_of_tree e ueof hp $$ Herrs Htr

end err

end WalFs
end EtcdGrove
end Perennial
