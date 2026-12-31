# Data and dependency notices

The MIT license in this project applies to original software and documentation. Each outside work retains its original terms. A source link or a reported numerical result does not transfer copyright in that source.

## Water-tank measurements

The Kuopio Tomography Challenge 2023 (KTC2023) team produced the water reference, target recordings and reference masks. Credit M. Räsänen, P. Kuusela, J. Jauhiainen, M. Arif, K. Scheel, T. Savolainen and A. Seppänen. See [the challenge paper](https://doi.org/10.3934/ammc.2024009), the [dataset record and terms](https://zenodo.org/records/10986692) and the [CUQI-DTU team mirror](https://github.com/CUQI-DTU/KTC2023-CUQI7/tree/c0e1bc7b286eeaa291b27bf2ef484099012e7abc).

The replay uses nine MATLAB files in the pinned mirror, four measurements, one water reference and four masks. SHA-256 digests and the source directory conventions are in [benchmarks/real_tank.py](benchmarks/real_tank.py). The version-3 record documents geometry corrections. The masks in this mirror may be earlier. Primary results concern voltage prediction. Raw MATLAB files are not in the source archive.

The embedded demonstration contains derived values, including rounded voltage changes on held-out drives and downsampled reference masks. The paper shows those masks next to the reconstructed fields. The [official dataset](https://zenodo.org/records/10986692) identifies the license as [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The derived water-tank data and masks retain this attribution and license. No license change to the underlying measurements or masks is intended.

## External solver

LIGHTCONE is used through an optional import. Its implementation is not bundled. The comparison table records the exact hashes of the three imported source files. The integration is a small numerical interoperability example.

## Scientific libraries

The optional simulation path imports [NumPy](https://numpy.org/) and [SciPy](https://scipy.org/). The optional figure regeneration path uses [ReportLab](https://www.reportlab.com/) and [Pillow](https://python-pillow.org/). The LaTeX manuscript uses Latin Modern. None of the numerical Python packages, external font installations, Node.js or the TeX distribution is bundled. The offline HTML contains the local application, measurement tables and computed data only. The default JavaScript test uses Node's built-in modules.
