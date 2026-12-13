//go:build linux

package semantics

import (
	"io"
	"os"
)

// A regular file's offset after a failed (*File).Write: advanced by the bytes
// that landed, which Write returns with the error (Go model of os,
// models/os/model.go; 2026-12-04, unit wal-stuck, coordinator-E's OK on #50
// 7402380252).
//
// Decision: the model's Write issues the pwrite(2)s itself (the extension's
// PWrite at the offset, EINTR retried, at most 1 GiB each) and, on an error,
// returns the count landed before it and moves the offset past exactly that
// count. Until 2026-12-04 it called WriteAt, which drops the count on an error,
// returned any count and left the offset unknown (-1), so that a later
// non-empty Write or Seek(_, io.SeekCurrent) was stuck. WriteAt is unchanged:
// Go's (*File).WriteAt breaks out of its loop on an error before adding the
// count, and returns (0, err) after a short pwrite (measured: TestMaxBytes).
// A short count with no error does not happen for a regular file: poll's
// FD.Write loops until all of b is written or a call fails (and a zero count
// with no error is io.ErrUnexpectedEOF there, which the extension's PWrite,
// landing at least one byte or failing, never gives).
//
// Lean: Code/os.lean (translated from models/os/model.go): File.Write.impl; its
// specs Proof/os/ (os.File.Write's error arm keeps os.ownOff at off + n).
//
// Allowed: Write's n the landed prefix (here maxBytes - off), err EFBIG, the
// offset off + n; then a Write at maxBytes returns (0, EFBIG) and the offset
// stays.
// Excluded: an offset other than off + n after the error.
//
// Why: measured on the stock-ext4 configuration (models_test.go TestWriteErrorOffset, run
// by run-models-on-stock-ext4.sh; the run's output in this file's commit message and
// notes/axiom-review/os-write-error/). From the source: Go's os.(*File).Write
// (file.go) returns poll.FD.Write's count with its error; FD.Write
// (internal/poll/fd_unix.go) accumulates nn over write(2) calls and returns
// nn with the first error; write(2) advances f_pos by what it wrote
// (fs/read_write.c, ksys_write: the position is stored after vfs_write
// returns a count), and a failed call (EFBIG at s_maxbytes,
// generic_write_check_limits) moves nothing. Which client needs it: the WAL
// under no I/O errors, whose tail may reach s_maxbytes (EFBIG: Save returns
// an error, the server Fatals) while the other writer thread still uses the
// handle (Save/SaveSnapshot Seek(0, io.SeekCurrent) after encoding;
// notes/wal-units/noioerr.md, "Decision (2026-12-04)").
func WriteErrorOffset(dir string) {
	const maxBytes = int64(0xffffffff000)
	f, _ := os.Create(dir + "/f")
	off := maxBytes - 4096 - 100
	_, _ = f.Seek(off, io.SeekStart)
	n, err := f.Write(fill(8192, 'a')) // n == 4196, EFBIG
	cur, _ := f.Seek(0, io.SeekCurrent) // off + n == maxBytes
	m, err2 := f.Write(fill(10, 'b'))   // (0, EFBIG)
	cur2, _ := f.Seek(0, io.SeekCurrent) // maxBytes
	_, _, _, _, _, _ = n, err, cur, m, err2, cur2
	f.Close()
}
