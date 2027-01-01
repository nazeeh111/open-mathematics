# Eleven walk readings predict 72 magnetic responses

The inputs are eleven rational numbers measured in a mathematical model of a walk. The targets include four-spin statistics in a magnet with a new layer added. We have frozen the predictions below before running the independent spin calculation.

[Input readings](results/layer_readings.csv) · [All predictions](results/layer_predictions.csv) · [Scoring plan](notes/layers-protocol.md) · [Generate the readings](src/layer_walk.py) · [Recover the couplings and forecast](src/layer_predict.py)

## The experiment

Send a walker from level one to the far side of a six-level strip. It can rise, fall or stay at the same level. Its horizontal step is equally likely to be left or right. The distance is one unit for a change of level and two for a step on the same level. Repeat with the sixth level removed. In each experiment measure a few averages of the cosine of a multiple of the exit position.

From those averages we recover the parameters of a honeycomb magnet. There are six couplings along the rows and five between them. The inverse calculation uses exact rational arithmetic on their transformed values.

Now change the magnet. Predict the correlation of two spins on opposite edges and the covariance of two products of neighboring boundary spins. The table shows the closest horizontal offset allowed by each geometry.

| Magnet | Spin correlation | Covariance |
| --- | ---: | ---: |
| Original | 0.16722884357 | 0.00170732626 |
| Reordered layers and seams | 0.18202497673 | 0.00213139784 |
| Weaker central seam | 0.10281739518 | 0.00076958422 |
| Extra layer | 0.13667398691 | 0.00078767554 |

The inputs are synthetic and exact. The walk and magnetic model have a specified mathematical correspondence. The aim is to test both the inverse calculation and the predictions after changing the system. Recovery from noisy data is a separate problem.
