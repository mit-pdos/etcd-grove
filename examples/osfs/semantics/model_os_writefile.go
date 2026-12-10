//go:build linux

package semantics

import (
	"os"
)

// os.WriteFile is Go's body; an empty File.Write returns (0, nil) on a
// writable fd, and nil or any errno on another (translation, and a
// trusted-model change; a draft pending review, 2026-11-13; the writable case
// tightened 2026-12-10, #85, pending Upamanyu's and Frans's approval).
//
// Decision: WriteFile is translated (OpenFile with O_WRONLY|O_CREATE|O_TRUNC,
// Write, Close: the models). A Write of an empty slice, which Go issues as a
// zero-byte write(2), changes nothing (no data step, the offset unchanged) and
// asks the extension one question, whether the fd has write access (the query
// FdWritable: a file's fd opened O_WRONLY or O_RDWR, the kernel's
// FMODE_WRITE). On a writable fd it returns (0, nil); on any other fd (a
// read-only one, a directory's, a closed one) (0, nil) or (0,
// &PathError{"write", name, Errno(e)}) for any errno. Until 2026-12-10 any
// errno on a writable fd too (the model did not know the fd's mode), so that
// no premise on I/O errors (NoIoErr) could exclude an error from
// fileutil.IsDirWriteable's probe (the #85 lead's finding, bdA6:
// wal.Create's CreateDirAll, wal.go:143). Until 2026-11-13 a panic.
//
// Lean: models/os/model.go: (*File).Write (the l == 0 case; translated,
// Code/os.lean: File.Write.impl), fsFdWritable (models/os/stubs.go; its
// GooseLang model TrustedCode/os.lean: fsFdWritable.impl; Code/os.toml's
// trusted); Impl.lean: "FdWritable" (OsFd.writable, set by Open from the
// access mode: acc ≠ O_RDONLY); Code/os.lean: WriteFile.impl (translated).
// Proofs: Proof/os/OffLong.lean (os.File.Write.wp_emptyK), GooseLang/Ext/Fs/
// Specs.lean (wp_osFdWritable, wp_osFdWritableAny).
//
// Allowed: below, the file .touch made (empty) and WriteFile nil; any errno
// from the open or the close (the extension's Open and Close may fail).
// Excluded: an error from the empty Write itself (WriteFile opens O_WRONLY,
// so its fd is writable); .touch with data.
//
// Why: measured (TestEmptyWrite, models_test.go: (0, nil) on a writable fd,
// EBADF on a read-only one, size and offset unchanged) and documented: POSIX
// write(): "If nbyte is zero and the file is a regular file, the write()
// function may detect and return errors as described below. In the absence of
// errors, or if error detection is not performed, the write() function shall
// return zero and have no other results"; Linux (read in the 7.2 source; C is
// 7.0, the same code): vfs_write (fs/read_write.c:667-697) returns EBADF
// without FMODE_WRITE, EINVAL without FMODE_CAN_WRITE (ext4 regular files
// have it), EFAULT for a bad buffer (Go passes a valid one), then
// rw_verify_area (count 0: only a negative offset, which f_pos never is on
// ext4) and ext4_file_write_iter (fs/ext4/file.c:706-736):
// ext4_emergency_state (EIO after a forced shutdown, EROFS when emergency
// read-only, fs/ext4/ext4.h:2412-2419), then ext4_buffered_write_iter
// (:302-323) whose ext4_write_checks returns the count 0 from
// generic_write_checks_count (`if (!*count) return 0`) before any limit or
// space check, so 0. Assumed: ext4 is neither shut down nor emergency
// read-only. On C (env_config.go: a device with no media errors, ext4's
// default errors=continue) the emergency states come only from a journal
// abort (ext4_handle_error's force_ro: a jbd2 I/O error, or ENOMEM at a
// critical moment in log management) or an administrator's
// EXT4_IOC_SHUTDOWN; neither is part of C. (The alternative, for review: an
// extension step "WriteEmpty" with an errno arm that NoIoErr covers, as every
// other call's; it needs no such assumption in the semantics itself, at the
// cost of a new IoCovers case.) etcd's fileutil.IsDirWriteable writes an
// empty file with WriteFile (from TouchDirAll, the WAL's directory check).
func WriteEmptyFile(dir string) {
	os.WriteFile(dir+"/.touch", []byte(""), 0o600)
	os.Remove(dir + "/.touch")
}
