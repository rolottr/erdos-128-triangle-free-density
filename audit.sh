#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 "${1:?pass an absolute path to lean_gate.py}" --root . --module Sparse.Main \
  --theorem Sparse.reduction \
  --theorem Sparse.restricted128 \
  --theorem Sparse.four \
  --theorem Sparse.balanced_four \
  --theorem Sparse.defect \
  --theorem Sparse.rounding \
  --theorem Sparse.pentagon \
  --theorem Sparse.positive1 \
  --theorem Sparse.positive2 \
  --theorem Sparse.Tensor.order \
  --theorem Sparse.Tensor.graph \
  --theorem Sparse.Tensor.chromatic \
  --theorem Sparse.Tensor.alpha \
  --theorem Sparse.Tensor.regular \
  --theorem Sparse.Tensor.obstruction \
  --theorem Sparse.max_cut \
  --theorem Sparse.cut_reduction \
  --theorem Sparse.defect_sharp \
  --theorem Sparse.affine \
  --theorem Sparse.moment_half \
  --theorem Sparse.tensor_parameters \
  --theorem Sparse.near_three \
  --theorem Sparse.near128 \
  --theorem Sparse.near_witness \
  --theorem Sparse.remaining \
  --theorem Sparse.witness
