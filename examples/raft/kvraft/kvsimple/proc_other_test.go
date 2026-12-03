//go:build !linux

package kvsimple

import "os/exec"

// dieWithParent: only Linux has a parent-death signal; elsewhere a test that dies may leave its
// processes behind.
func dieWithParent(cmd *exec.Cmd) {}
