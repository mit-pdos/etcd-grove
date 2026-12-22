#!/usr/bin/env python3
"""The model of github.com/golang/protobuf v1.5.4 as a Go module: v1.5.4 with this directory's
packages in place of its own (its `proto`, MessageV2 without protobuf-go's reflection: proto/model.go).

    models/golang-protobuf/gomodel.py assemble DIR       write the model module into DIR (new or empty)
    models/golang-protobuf/gomodel.py run MODDIR GOARGS  run `go GOARGS` in the module MODDIR with
                                                         github.com/golang/protobuf replaced by the model

The same assembly as models/protobuf-go/gomodel.py (whose functions this script runs, with this
directory's module path, version and packages): the module from the module cache, the upstream
non-test Go files of each package this directory has replaced by this directory's.
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location(
    "pbgomodel", os.path.join(os.path.dirname(HERE), "protobuf-go", "gomodel.py"))
g = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(g)
g.MODEL = HERE
g.PATH, g.VERSION = "github.com/golang/protobuf", "v1.5.4"
g.__doc__ = __doc__

if __name__ == "__main__":
    sys.exit(g.main())
